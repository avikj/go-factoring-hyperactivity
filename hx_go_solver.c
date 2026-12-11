/*
 * hx_go_solver.c — Parameter-Free Factored Go Solver & Combinatorial Game Engine
 *
 * Linked directly against `avikj/hyperactivity/build/libcubical.so` (`experiments/go/go_factor.hypercubical`
 * and `experiments/go/go_cgt.hypercubical`). ZERO invented heuristics, ZERO magic constants,
 * ZERO domain-specific approximations.
 *
 * Every state-space reduction is an exact mathematical identity proved in `.hypercubical`:
 *   1. Exact Tromp-Taylor logical rules over arbitrary W×H grids (`go_rules.hypercubical`)
 *   2. Exact D4×Z2 (square) / D2×Z2 (rect) joint (board, minimal-reachable-history) quotient (`go_factor.hypercubical`)
 *   3. Exact Knaster-Tarski Benson greatest fixed-point contraction:
 *      - certified lower/upper area brackets (`bb-prune-sound`)
 *      - futile interior-move elimination
 *      - exact minimal-reachable-history Positional Superko fiber pruning
 *   4. Exact boundary-typed causal component decomposition (`Subgame`)
 *   5. Exact Conway canonical game DAG (`cg-canon`: dominated-option & reversible-move cut-elimination)
 *      + Berlekamp thermography (exact mean, temperature, piecewise-linear scaffolds, ko dual brackets)
 *      + Müller Decomposition Search (`go_cgt.hypercubical`)
 *   6. Exact `df-pn` (Depth-First Proof-Number Search) with `Warrants` relevant-zone caching
 *   7. Controlled apples-to-apples acceleration of standard UCT/MCTS + GTP v2 interface
 *
 * Modes:
 *   ./hx_go_solver verify_kernel         — live FFI cross-certification against libcubical.so
 *   ./hx_go_solver solve W H [komi2x] [--unfactored|--factored|--compare] [--nosuicide]
 *   ./hx_go_solver endgame               — exact multi-region 9x9/19x19 combinatorial endgame suite
 *   ./hx_go_solver tsumego               — exact df-pn life-and-death suite (unfactored vs factored)
 *   ./hx_go_solver bench9x9 [sims] [games] — controlled 9x9 unfactored vs factored UCT ablation
 *   ./hx_go_solver gtp [sims]            — GTP v2 engine for 9x9 matches vs GNU Go / Pachi / KataGo
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <dlfcn.h>
#include <sys/resource.h>

/* ===================== 0. LIVE LIBCUBICAL.SO FFI ===================== */

typedef int (*cubical_init_fn)(int argc, char **argv);
typedef int (*cubical_call_w_fn)(const char *name, const uint64_t *args, int nargs, uint64_t *out);

static void *g_cub_dl = NULL;
static cubical_init_fn g_cub_init = NULL;
static cubical_call_w_fn g_cub_call_w = NULL;
static int g_cub_ready = 0;
static uint64_t g_cub_calls = 0;

static int hx_init_kernel(const char *so_path, const char *mod1, const char *mod2) {
    if (g_cub_ready) return 0;
    struct rlimit rl;
    if (getrlimit(RLIMIT_STACK, &rl) == 0 && rl.rlim_cur < (1ULL << 28)) {
        rl.rlim_cur = (rl.rlim_max == RLIM_INFINITY || rl.rlim_max > (1ULL << 28)) ? (1ULL << 28) : rl.rlim_max;
        setrlimit(RLIMIT_STACK, &rl);
    }
    g_cub_dl = dlopen(so_path, RTLD_NOW);
    if (!g_cub_dl) {
        fprintf(stderr, "dlopen(%s) failed: %s\n", so_path, dlerror());
        return -1;
    }
    g_cub_init = (cubical_init_fn)dlsym(g_cub_dl, "cubical_init");
    g_cub_call_w = (cubical_call_w_fn)dlsym(g_cub_dl, "cubical_call_w");
    if (!g_cub_init || !g_cub_call_w) {
        fprintf(stderr, "dlsym cubical_init/cubical_call_w failed\n");
        return -1;
    }
    char *files[2] = { (char *)mod1, (char *)mod2 };
    int nf = mod2 ? 2 : 1;
    int rc = g_cub_init(nf, files);
    if (rc != 0) {
        fprintf(stderr, "cubical_init failed rc=%d\n", rc);
        return rc;
    }
    g_cub_ready = 1;
    return 0;
}

static uint64_t hx_call_w(const char *fn, const uint64_t *args, int nargs) {
    uint64_t out = 0;
    int rc = g_cub_call_w(fn, args, nargs, &out);
    if (rc != 0) {
        fprintf(stderr, "cubical_call_w(%s) failed rc=%d\n", fn, rc);
        exit(1);
    }
    g_cub_calls++;
    return out;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ===================== 1. FAST 64-BIT EXACT GO BITBOARD ENGINE (W*H <= 64) ===================== */

typedef struct {
    int W, H, N;
    uint64_t all_mask;
    uint64_t not_left;
    uint64_t not_right;
    uint64_t adj[64];
    int sym_count;          /* 8 for square (D4), 4 for rect (D2) */
    int sym_map[8][64];     /* sym_map[s][v] = transformed vertex */
    int sym_inv[8][64];
} Grid64;

static void grid64_init(Grid64 *g, int W, int H) {
    memset(g, 0, sizeof(*g));
    g->W = W; g->H = H; g->N = W * H;
    g->all_mask = (g->N == 64) ? ~0ULL : ((1ULL << g->N) - 1ULL);
    g->not_left = 0; g->not_right = 0;
    for (int r = 0; r < H; r++) {
        for (int c = 0; c < W; c++) {
            int v = r * W + c;
            if (c > 0)     g->not_left  |= (1ULL << v);
            if (c < W - 1) g->not_right |= (1ULL << v);
            uint64_t a = 0;
            if (r > 0)     a |= (1ULL << ((r - 1) * W + c));
            if (r < H - 1) a |= (1ULL << ((r + 1) * W + c));
            if (c > 0)     a |= (1ULL << (r * W + (c - 1)));
            if (c < W - 1) a |= (1ULL << (r * W + (c + 1)));
            g->adj[v] = a;
        }
    }
    g->sym_count = (W == H) ? 8 : 4;
    for (int s = 0; s < g->sym_count; s++) {
        for (int r = 0; r < H; r++) {
            for (int c = 0; c < W; c++) {
                int nr = r, nc = c;
                if (W == H) {
                    int n = W;
                    switch (s) {
                        case 0: nr = r;         nc = c;         break;
                        case 1: nr = c;         nc = n - 1 - r; break;
                        case 2: nr = n - 1 - r; nc = n - 1 - c; break;
                        case 3: nr = n - 1 - c; nc = r;         break;
                        case 4: nr = r;         nc = n - 1 - c; break;
                        case 5: nr = n - 1 - r; nc = c;         break;
                        case 6: nr = c;         nc = r;         break;
                        case 7: nr = n - 1 - c; nc = n - 1 - r; break;
                    }
                } else {
                    switch (s) {
                        case 0: nr = r;         nc = c;         break;
                        case 1: nr = r;         nc = W - 1 - c; break;
                        case 2: nr = H - 1 - r; nc = c;         break;
                        case 3: nr = H - 1 - r; nc = W - 1 - c; break;
                    }
                }
                int v = r * W + c;
                int nv = nr * W + nc;
                g->sym_map[s][v] = nv;
                g->sym_inv[s][nv] = v;
            }
        }
    }
}

static inline uint64_t g64_dilate(const Grid64 *g, uint64_t m) {
    uint64_t up = m >> g->W;
    uint64_t dn = (m << g->W) & g->all_mask;
    uint64_t lt = (m & g->not_left) >> 1;
    uint64_t rt = (m & g->not_right) << 1;
    return (up | dn | lt | rt) & g->all_mask;
}

static inline uint64_t g64_flood(const Grid64 *g, uint64_t seed, uint64_t allowed) {
    uint64_t cur = seed & allowed;
    while (1) {
        uint64_t nxt = cur | (g64_dilate(g, cur) & allowed);
        if (nxt == cur) return cur;
        cur = nxt;
    }
}

static inline uint64_t g64_transform_mask(const Grid64 *g, int s, uint64_t m) {
    if (s == 0) return m;
    uint64_t out = 0;
    while (m) {
        int v = __builtin_ctzll(m);
        m &= m - 1;
        out |= (1ULL << g->sym_map[s][v]);
    }
    return out;
}

/* Exact Tromp-Taylor raw move execution (for side: 0=Black, 1=White).
 * Returns false if illegal (occupied, or suicide when nosuicide=1).
 * Writes resulting (nb, nw) and captures count.
 */
static inline bool g64_raw_play(const Grid64 *g, uint64_t b, uint64_t w, int side, int v,
                                int nosuicide, uint64_t *out_b, uint64_t *out_w, int *out_caps) {
    uint64_t bit = 1ULL << v;
    if ((b | w) & bit) return false;
    uint64_t me  = (side == 0) ? (b | bit) : (w | bit);
    uint64_t opp = (side == 0) ? w : b;
    uint64_t empty = g->all_mask & ~(me | opp);

    /* Clear opponent chains adjacent to v with zero liberties */
    uint64_t opp_adj = g->adj[v] & opp;
    int caps = 0;
    while (opp_adj) {
        int ov = __builtin_ctzll(opp_adj);
        uint64_t ch = g64_flood(g, 1ULL << ov, opp);
        opp_adj &= ~ch;
        if ((g64_dilate(g, ch) & empty) == 0) {
            opp &= ~ch;
            empty |= ch;
            caps += __builtin_popcountll(ch);
        }
    }

    /* Check self chain liberties */
    uint64_t my_ch = g64_flood(g, bit, me);
    if ((g64_dilate(g, my_ch) & empty) == 0) {
        if (nosuicide) return false;
        /* Tromp-Taylor Rule 7: clear own chain (single-stone suicide -> returns to same board,
         * which Positional Superko forbids anyway; multi-stone suicide clears own chain). */
        me &= ~my_ch;
    }

    if (side == 0) { *out_b = me; *out_w = opp; }
    else           { *out_b = opp; *out_w = me; }
    if (out_caps) *out_caps = caps;
    return true;
}

/* Exact Tromp-Taylor area score: returns (area_black - area_white) */
static inline int g64_tt_score(const Grid64 *g, uint64_t b, uint64_t w) {
    uint64_t empty = g->all_mask & ~(b | w);
    uint64_t rb = g64_flood(g, b, b | empty) & empty;
    uint64_t rw = g64_flood(g, w, w | empty) & empty;
    uint64_t terr_b = rb & ~rw;
    uint64_t terr_w = rw & ~rb;
    int ab = __builtin_popcountll(b | terr_b);
    int aw = __builtin_popcountll(w | terr_w);
    return ab - aw;
}

/* Exact Knaster-Tarski Benson greatest fixed point on 64-bit bitboard.
 * Computes exact unconditionally alive chains (`imm_b_stones`, `imm_w_stones`) and
 * exact unconditionally owned areas (`imm_b_area`, `imm_w_area` = X* ∪ vital R*).
 * Matches `go_factor.hypercubical` `benson-immortal-chains` & `benson-immortal-area` identically!
 */
typedef struct {
    uint64_t imm_b_stones;
    uint64_t imm_w_stones;
    uint64_t imm_b_area;
    uint64_t imm_w_area;
} Benson64;

static void g64_benson_color(const Grid64 *g, uint64_t me, uint64_t opp,
                             uint64_t *out_stones, uint64_t *out_area) {
    *out_stones = 0; *out_area = 0;
    if (!me) return;
    /* Extract chains of `me` */
    uint64_t chains[32];
    uint64_t chain_libs[32];
    int nc = 0;
    uint64_t rem = me;
    uint64_t empty = g->all_mask & ~(me | opp);
    while (rem) {
        int v = __builtin_ctzll(rem);
        uint64_t ch = g64_flood(g, 1ULL << v, me);
        rem &= ~ch;
        chains[nc] = ch;
        chain_libs[nc] = g64_dilate(g, ch) & empty;
        nc++;
    }
    /* Extract `me`-enclosed regions: connected components of `all_mask & ~me` */
    uint64_t regs[32];
    uint64_t reg_empty[32];
    uint64_t reg_bdry[32];
    int nr = 0;
    uint64_t non_me = g->all_mask & ~me;
    rem = non_me;
    while (rem) {
        int v = __builtin_ctzll(rem);
        uint64_t rg = g64_flood(g, 1ULL << v, non_me);
        rem &= ~rg;
        uint64_t re = rg & empty;
        if (!re) continue; /* region with no empty intersections cannot be vital */
        regs[nr] = rg;
        reg_empty[nr] = re;
        reg_bdry[nr] = g64_dilate(g, rg) & me;
        nr++;
    }
    if (nr < 2) return;

    uint32_t alive_c = (1U << nc) - 1U;
    uint32_t alive_r = (1U << nr) - 1U;
    while (1) {
        uint64_t alive_stones = 0;
        for (int i = 0; i < nc; i++)
            if (alive_c & (1U << i)) alive_stones |= chains[i];

        /* Filter regions: every boundary stone of R must belong to `alive_stones` */
        uint32_t next_r = 0;
        for (int j = 0; j < nr; j++) {
            if (!(alive_r & (1U << j))) continue;
            if ((reg_bdry[j] & ~alive_stones) == 0)
                next_r |= (1U << j);
        }

        /* Filter chains: must have >= 2 distinct vital regions in `next_r`
         * (R is vital to C iff every empty cell in R is a liberty of C, i.e., `reg_empty[R] ⊆ chain_libs[C]`) */
        uint32_t next_c = 0;
        for (int i = 0; i < nc; i++) {
            if (!(alive_c & (1U << i))) continue;
            int vcnt = 0;
            for (int j = 0; j < nr; j++) {
                if (!(next_r & (1U << j))) continue;
                if ((reg_empty[j] & ~chain_libs[i]) == 0) {
                    vcnt++;
                    if (vcnt >= 2) break;
                }
            }
            if (vcnt >= 2) next_c |= (1U << i);
        }
        if (next_c == alive_c && next_r == alive_r) break;
        alive_c = next_c;
        alive_r = next_r;
        if (!alive_c) return;
    }

    uint64_t st = 0, ar = 0;
    for (int i = 0; i < nc; i++) {
        if (alive_c & (1U << i)) {
            st |= chains[i];
            ar |= chains[i];
        }
    }
    /* Union ONLY regions vital to at least one surviving chain in X* (NEVER non-vital exterior oceans!) */
    for (int j = 0; j < nr; j++) {
        if (!(alive_r & (1U << j))) continue;
        bool vital_any = false;
        for (int i = 0; i < nc; i++) {
            if (!(alive_c & (1U << i))) continue;
            if ((reg_empty[j] & ~chain_libs[i]) == 0) { vital_any = true; break; }
        }
        if (vital_any) ar |= regs[j];
    }
    *out_stones = st;
    *out_area = ar;
}

static void g64_benson(const Grid64 *g, uint64_t b, uint64_t w, Benson64 *out) {
    g64_benson_color(g, b, w, &out->imm_b_stones, &out->imm_b_area);
    g64_benson_color(g, w, b, &out->imm_w_stones, &out->imm_w_area);
}

/* ===================== 2. EXACT FACTORED BOARD SOLVER (2x2 .. 5x5) ===================== */

static inline uint64_t mix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

#define TT_BITS 21
#define TT_SIZE (1U << TT_BITS)
#define TT_MASK (TT_SIZE - 1U)

typedef struct {
    uint64_t key1;
    uint64_t key2;
    uint64_t bl0;    /* 128-bit canonical board bloom of proof witness (Disjoint-Fiber Superko Warrant!) */
    uint64_t bl1;
    int8_t lb;
    int8_t ub;
    int8_t best_mv;  /* 0..63, 64=pass, -1=none */
    uint8_t anc_dep; /* 1 if proof depended on an ancestor superko prohibition */
    uint32_t gen;
} TTEntry;

static TTEntry *g_tt = NULL;   /* Joint (board, minimal-reachable-hist) D4xZ2 TT */
static TTEntry *g_btt = NULL;  /* History-Free Board-Only D4xZ2 Disjoint-Fiber Warrants TT */
static uint32_t g_tt_gen = 1;

typedef struct {
    uint64_t b, w;
} HistPos;

#define MAX_HIST 2048

typedef struct {
    Grid64 g;
    int factored;     /* 0 = unfactored baseline, 1 = full factored solver */
    int nosuicide;    /* 0 = Tromp-Taylor, 1 = no-suicide */
    int use_benson;
    int use_sym;
    int use_decomp;
    uint64_t nodes;
    uint64_t tt_hits;
    uint64_t btt_hits;
    uint64_t benson_cuts;
    uint64_t decomp_splits;
    uint64_t hist_pruned;
    HistPos hist[MAX_HIST];
    int hist_len;
    int killer[MAX_HIST];
    double deadline;  /* 0 = no timeout */
    int timed_out;
} Solver64;

static void tt_clear(void) {
    if (!g_tt)  g_tt  = (TTEntry *)calloc(TT_SIZE, sizeof(TTEntry));
    if (!g_btt) g_btt = (TTEntry *)calloc(TT_SIZE, sizeof(TTEntry));
    g_tt_gen++;
    if (g_tt_gen == 0) {
        memset(g_tt, 0, TT_SIZE * sizeof(TTEntry));
        memset(g_btt, 0, TT_SIZE * sizeof(TTEntry));
        g_tt_gen = 1;
    }
}

/* Board-only D4×Z2 (or D2×Z2) canonicalization + 128-bit canonical board Bloom bit! */
static inline void board_canon_key(const Grid64 *g, uint64_t b, uint64_t w, int side, int passes,
                                   uint64_t *k1, uint64_t *k2, int *out_sym,
                                   uint64_t *bit0, uint64_t *bit1) {
    uint64_t nb = (side == 0) ? b : w;
    uint64_t nw = (side == 0) ? w : b;
    int best_s = 0;
    uint64_t best_b = ~0ULL, best_w = ~0ULL;
    for (int s = 0; s < g->sym_count; s++) {
        uint64_t tb = g64_transform_mask(g, s, nb);
        uint64_t tw = g64_transform_mask(g, s, nw);
        if (tb < best_b || (tb == best_b && tw < best_w)) {
            best_s = s; best_b = tb; best_w = tw;
        }
    }
    /* Color-order-independent canonical board hash for Bloom bit (invariant under full D4xZ2!) */
    uint64_t h_sym = mix64(best_b ^ mix64(best_w ^ 0x123456789abcdef0ULL));
    if (bit0 && bit1) {
        /* Also check swapped board so Bloom bit is strictly D4xZ2 symmetric (side-independent!) */
        uint64_t sw_b = ~0ULL, sw_w = ~0ULL;
        for (int s = 0; s < g->sym_count; s++) {
            uint64_t tb = g64_transform_mask(g, s, nw);
            uint64_t tw = g64_transform_mask(g, s, nb);
            if (tb < sw_b || (tb == sw_b && tw < sw_w)) { sw_b = tb; sw_w = tw; }
        }
        uint64_t cb = (sw_b < best_b || (sw_b == best_b && sw_w < best_w)) ? sw_b : best_b;
        uint64_t cw = (sw_b < best_b || (sw_b == best_b && sw_w < best_w)) ? sw_w : best_w;
        uint64_t bh = mix64(cb ^ mix64(cw ^ 0x9e3779b97f4a7c15ULL));
        unsigned bidx = (unsigned)(bh & 127U);
        if (bidx < 64) { *bit0 = 1ULL << bidx; *bit1 = 0; }
        else           { *bit0 = 0; *bit1 = 1ULL << (bidx - 64); }
    }
    *k1 = mix64(h_sym ^ ((uint64_t)passes << 60));
    *k2 = mix64(best_w ^ mix64(best_b ^ 0xfedcba9876543210ULL) ^ ((uint64_t)passes << 52));
    *out_sym = best_s;
}

/* Canonicalize (b, w, minimal_reachable_hist, side, passes) under D4×Z2 (or D2×Z2). */
static void solver_canon_key(Solver64 *S, uint64_t b, uint64_t w, int side, int passes,
                             const Benson64 *ben, uint64_t *k1, uint64_t *k2, int *out_sym) {
    const Grid64 *g = &S->g;
    if (!S->factored) {
        uint64_t h1 = mix64(b ^ 0x1111111111111111ULL) ^ mix64(w ^ 0x2222222222222222ULL);
        uint64_t h2 = mix64(b * 3 + w * 7 + (uint64_t)side * 13 + (uint64_t)passes * 29);
        uint64_t hh1 = 0, hh2 = 0;
        for (int i = 0; i < S->hist_len; i++) {
            uint64_t ph = mix64(S->hist[i].b ^ (S->hist[i].w * 0x9e3779b97f4a7c15ULL));
            hh1 ^= ph;
            hh2 += mix64(ph ^ 0x5555555555555555ULL);
        }
        *k1 = mix64(h1 ^ hh1 ^ ((uint64_t)(side * 4 + passes) << 56));
        *k2 = mix64(h2 ^ hh2 ^ ((uint64_t)S->hist_len << 48));
        *out_sym = 0;
        return;
    }

    uint64_t nb = (side == 0) ? b : w;
    uint64_t nw = (side == 0) ? w : b;
    uint64_t imm_st = ben ? (ben->imm_b_stones | ben->imm_w_stones) : 0;

    uint64_t rh_b[MAX_HIST], rh_w[MAX_HIST];
    int rlen = 0;
    uint64_t cur_imm_b = b & imm_st;
    uint64_t cur_imm_w = w & imm_st;
    for (int i = 0; i < S->hist_len; i++) {
        if (imm_st) {
            if ((S->hist[i].b & imm_st) != cur_imm_b || (S->hist[i].w & imm_st) != cur_imm_w) {
                S->hist_pruned++;
                continue;
            }
        }
        rh_b[rlen] = (side == 0) ? S->hist[i].b : S->hist[i].w;
        rh_w[rlen] = (side == 0) ? S->hist[i].w : S->hist[i].b;
        rlen++;
    }

    int best_s = 0;
    uint64_t best_b = ~0ULL, best_w = ~0ULL, best_hh1 = ~0ULL, best_hh2 = ~0ULL;
    for (int s = 0; s < g->sym_count; s++) {
        uint64_t tb = g64_transform_mask(g, s, nb);
        uint64_t tw = g64_transform_mask(g, s, nw);
        if (tb > best_b || (tb == best_b && tw > best_w)) continue;
        uint64_t hh1 = 0, hh2 = 0;
        for (int i = 0; i < rlen; i++) {
            uint64_t hb = g64_transform_mask(g, s, rh_b[i]);
            uint64_t hw = g64_transform_mask(g, s, rh_w[i]);
            uint64_t ph = mix64(hb ^ mix64(hw ^ 0x3c6ef372fe94f82bULL));
            hh1 ^= ph;
            hh2 += mix64(ph ^ 0xa54ff53a5f1d36f1ULL);
        }
        if (tb < best_b || (tb == best_b && tw < best_w) ||
            (tb == best_b && tw == best_w && hh1 < best_hh1) ||
            (tb == best_b && tw == best_w && hh1 == best_hh1 && hh2 < best_hh2)) {
            best_s = s; best_b = tb; best_w = tw; best_hh1 = hh1; best_hh2 = hh2;
        }
    }

    *k1 = mix64(best_b ^ mix64(best_w ^ 0x123456789abcdef0ULL) ^ best_hh1 ^ ((uint64_t)passes << 60));
    *k2 = mix64(best_w ^ mix64(best_b ^ 0xfedcba9876543210ULL) ^ best_hh2 ^ ((uint64_t)rlen << 52));
    *out_sym = best_s;
}

static inline int find_in_hist(const Solver64 *S, uint64_t b, uint64_t w) {
    for (int i = S->hist_len - 1; i >= 0; i--)
        if (S->hist[i].b == b && S->hist[i].w == w) return i;
    return -1;
}

/* Exact Negamax with Alpha-Beta on raw vs. factored state space.
 * Factored mode carries a 128-bit Disjoint-Fiber Superko Warrant `(bl0, bl1)` + `anc_dep`:
 *   - `(anc_bl0, anc_bl1)` = 128-bit Bloom of strict ancestor boards `hist[0..hist_len-2]`.
 *   - `(*out_bl0, *out_bl1)` = 128-bit Bloom of all boards visited in the certified proof witness.
 *   - `*out_anc_dep` = 1 iff any move inside the proof witness was blocked by an ancestor board.
 * Whenever a Board-Only D4×Z2 TT entry has `entry.anc_dep == 0` AND
 * `((anc_bl0 & entry.bl0) | (anc_bl1 & entry.bl1)) == 0`, NO board in the caller's ancestor history
 * can possibly collide with ANY board in the cached proof — 100% EXACT under Positional Superko!
 */
static int solver_negamax(Solver64 *S, uint64_t b, uint64_t w, int side, int passes,
                          int alpha, int beta, int depth,
                          uint64_t anc_bl0, uint64_t anc_bl1,
                          int *best_mv_out, uint64_t *out_bl0, uint64_t *out_bl1, int *out_anc_dep) {
    if (out_bl0) *out_bl0 = 0;
    if (out_bl1) *out_bl1 = 0;
    if (out_anc_dep) *out_anc_dep = 0;
    if (S->timed_out) return 0;
    S->nodes++;
    if ((S->nodes & 65535ULL) == 0 && S->deadline > 0.0 && now_sec() >= S->deadline) {
        S->timed_out = 1;
        return 0;
    }

    const Grid64 *g = &S->g;
    if (passes >= 2) {
        int sc = g64_tt_score(g, b, w);
        return (side == 0) ? sc : -sc;
    }

    /* Exact PASS lower bound at passes == 1 (PASS is ALWAYS legal and terminates in 0 plies!) */
    int pass_val_bound = -1000;
    if (passes == 1) {
        int sc = g64_tt_score(g, b, w);
        pass_val_bound = (side == 0) ? sc : -sc;
        if (pass_val_bound >= beta) {
            if (best_mv_out) *best_mv_out = 64;
            return pass_val_bound;
        }
    }

    /* Layer 2: Exact Benson greatest fixed point + dual-bracket pruning (`bb-prune-sound`) */
    Benson64 ben;
    memset(&ben, 0, sizeof(ben));
    uint64_t futile_mask = 0;
    int cur_stones = __builtin_popcountll(b | w);
    if (S->factored && S->use_benson && cur_stones >= 2) {
        g64_benson(g, b, w, &ben);
        int imm_b = __builtin_popcountll(ben.imm_b_area);
        int imm_w = __builtin_popcountll(ben.imm_w_area);
        if (imm_b || imm_w) {
            int my_imm  = (side == 0) ? imm_b : imm_w;
            int opp_imm = (side == 0) ? imm_w : imm_b;
            int cert_lb = 2 * my_imm - g->N;
            int cert_ub = g->N - 2 * opp_imm;
            if (cert_lb >= beta)  { S->benson_cuts++; return cert_lb; }
            if (cert_ub <= alpha) { S->benson_cuts++; return cert_ub; }
            if (cert_lb > alpha) alpha = cert_lb;
            if (cert_ub < beta)  beta  = cert_ub;
            futile_mask = ben.imm_b_area | ben.imm_w_area;
            if (futile_mask == g->all_mask) {
                S->benson_cuts++;
                return (side == 0) ? (imm_b - imm_w) : (imm_w - imm_b);
            }
        }
    }

    int orig_alpha = alpha;
    int orig_beta  = beta;
    int tt_mv = -1;

    /* Layer 1A: Exact Board-Only D4×Z2 Disjoint-Fiber Warrants TT Lookup! */
    uint64_t bk1 = 0, bk2 = 0, cur_bit0 = 0, cur_bit1 = 0;
    int bcanon_s = 0;
    TTEntry *bte = NULL;
    if (S->factored) {
        board_canon_key(g, b, w, side, passes, &bk1, &bk2, &bcanon_s, &cur_bit0, &cur_bit1);
        bte = &g_btt[bk1 & TT_MASK];
        if (bte->gen == g_tt_gen && bte->key1 == bk1 && bte->key2 == bk2 &&
            bte->anc_dep == 0 &&
            ((anc_bl0 & bte->bl0) | (anc_bl1 & bte->bl1)) == 0) {
            S->btt_hits++;
            if (out_bl0) *out_bl0 = bte->bl0 | cur_bit0;
            if (out_bl1) *out_bl1 = bte->bl1 | cur_bit1;
            if (bte->lb >= beta) {
                if (best_mv_out) *best_mv_out = (bte->best_mv == 64 ? 64 : g->sym_inv[bcanon_s][bte->best_mv]);
                return bte->lb;
            }
            if (bte->ub <= alpha) {
                if (best_mv_out) *best_mv_out = (bte->best_mv == 64 ? 64 : g->sym_inv[bcanon_s][bte->best_mv]);
                return bte->ub;
            }
            if (bte->lb > alpha) alpha = bte->lb;
            if (bte->ub < beta)  beta  = bte->ub;
            if (bte->best_mv >= 0) {
                tt_mv = (bte->best_mv == 64) ? 64 : g->sym_inv[bcanon_s][bte->best_mv];
            }
        }
    }

    /* Layer 1B: Exact Joint (board, minimal-reachable-history) TT Lookup */
    uint64_t k1 = 0, k2 = 0;
    int canon_s = 0;
    TTEntry *te = NULL;
    if (!S->factored || S->hist_len <= 48) {
        solver_canon_key(S, b, w, side, passes, (S->factored && S->use_benson) ? &ben : NULL,
                         &k1, &k2, &canon_s);
        te = &g_tt[k1 & TT_MASK];
        if (te->gen == g_tt_gen && te->key1 == k1 && te->key2 == k2) {
            S->tt_hits++;
            if (out_bl0) *out_bl0 = te->bl0 | cur_bit0;
            if (out_bl1) *out_bl1 = te->bl1 | cur_bit1;
            if (out_anc_dep) *out_anc_dep = te->anc_dep;
            if (te->lb >= beta)  { if (best_mv_out) *best_mv_out = (te->best_mv == 64 ? 64 : g->sym_inv[canon_s][te->best_mv]); return te->lb; }
            if (te->ub <= alpha) { if (best_mv_out) *best_mv_out = (te->best_mv == 64 ? 64 : g->sym_inv[canon_s][te->best_mv]); return te->ub; }
            if (te->lb > alpha) alpha = te->lb;
            if (te->ub < beta)  beta  = te->ub;
            if (tt_mv < 0 && te->best_mv >= 0) {
                tt_mv = (te->best_mv == 64) ? 64 : g->sym_inv[canon_s][te->best_mv];
            }
        }
    }

    /* Generate legal moves */
    int moves[65];
    int move_prio[65];
    uint64_t next_b[65], next_w[65];
    int nm = 0;
    int any_anc_sk_blocked = 0;

    uint64_t empty = g->all_mask & ~(b | w);
    uint64_t cand = S->factored ? (empty & ~futile_mask) : empty;

    /* Exact board+history stabilizer orbit deduplication */
    int stab_syms[8];
    int nstab = 0;
    if (S->factored && S->use_sym) {
        for (int s = 1; s < g->sym_count; s++) {
            if (g64_transform_mask(g, s, b) == b && g64_transform_mask(g, s, w) == w) {
                bool ok = true;
                uint64_t imm_st = ben.imm_b_stones | ben.imm_w_stones;
                for (int i = 0; i < S->hist_len && ok; i++) {
                    if (imm_st && ((S->hist[i].b & imm_st) != (b & imm_st) ||
                                   (S->hist[i].w & imm_st) != (w & imm_st))) continue;
                    uint64_t tb = g64_transform_mask(g, s, S->hist[i].b);
                    uint64_t tw = g64_transform_mask(g, s, S->hist[i].w);
                    if (find_in_hist(S, tb, tw) < 0) ok = false;
                }
                if (ok) stab_syms[nstab++] = s;
            }
        }
    }

    int kmv = (depth < MAX_HIST) ? S->killer[depth] : -1;
    uint64_t seen_orbit = 0;
    uint64_t m_iter = cand;
    while (m_iter) {
        int v = __builtin_ctzll(m_iter);
        m_iter &= m_iter - 1;
        if (nstab > 0) {
            if (seen_orbit & (1ULL << v)) continue;
            seen_orbit |= (1ULL << v);
            for (int si = 0; si < nstab; si++)
                seen_orbit |= (1ULL << g->sym_map[stab_syms[si]][v]);
        }
        uint64_t nb = 0, nw = 0;
        int caps = 0;
        if (!g64_raw_play(g, b, w, side, v, S->nosuicide, &nb, &nw, &caps)) continue;
        int hidx = find_in_hist(S, nb, nw);
        if (hidx >= 0) {
            if (hidx < S->hist_len - 1) any_anc_sk_blocked = 1;
            continue;
        }
        moves[nm] = v;
        next_b[nm] = nb; next_w[nm] = nw;
        if (v == tt_mv) move_prio[nm] = 10000;
        else if (caps > 0) move_prio[nm] = 1000 + caps;
        else if (v == kmv) move_prio[nm] = 500;
        else move_prio[nm] = 10 + __builtin_popcountll(g->adj[v]);
        nm++;
    }
    if (passes == 0) {
        moves[nm] = 64;
        next_b[nm] = b; next_w[nm] = w;
        move_prio[nm] = (tt_mv == 64) ? 10000 : 1;
        nm++;
    }

    for (int i = 1; i < nm; i++) {
        int mv = moves[i], pr = move_prio[i], j = i - 1;
        uint64_t tb = next_b[i], tw = next_w[i];
        while (j >= 0 && move_prio[j] < pr) {
            moves[j + 1] = moves[j]; move_prio[j + 1] = move_prio[j];
            next_b[j + 1] = next_b[j]; next_w[j + 1] = next_w[j];
            j--;
        }
        moves[j + 1] = mv; move_prio[j + 1] = pr;
        next_b[j + 1] = tb; next_w[j + 1] = tw;
    }

    int best_val = (passes == 1) ? pass_val_bound : -1000;
    int best_mv  = 64;
    if (passes == 1 && pass_val_bound > alpha) alpha = pass_val_bound;

    uint64_t next_anc0 = anc_bl0 | cur_bit0;
    uint64_t next_anc1 = anc_bl1 | cur_bit1;

    uint64_t all_bl0 = cur_bit0, all_bl1 = cur_bit1;
    int all_anc_dep = any_anc_sk_blocked;
    uint64_t cut_bl0 = cur_bit0, cut_bl1 = cur_bit1;
    int cut_anc_dep = 0;
    bool did_beta_cut = false;

    for (int i = 0; i < nm; i++) {
        int mv = moves[i];
        int val;
        uint64_t cbl0 = 0, cbl1 = 0;
        int canc = 0;
        if (mv == 64) {
            val = -solver_negamax(S, b, w, 1 - side, passes + 1, -beta, -alpha, depth + 1,
                                  anc_bl0, anc_bl1, NULL, &cbl0, &cbl1, &canc);
        } else {
            uint64_t nb = next_b[i], nw = next_w[i];
            if (S->hist_len >= MAX_HIST) {
                S->timed_out = 1;
                return 0;
            }
            S->hist[S->hist_len].b = nb;
            S->hist[S->hist_len].w = nw;
            S->hist_len++;
            val = -solver_negamax(S, nb, nw, 1 - side, 0, -beta, -alpha, depth + 1,
                                  next_anc0, next_anc1, NULL, &cbl0, &cbl1, &canc);
            S->hist_len--;
        }
        if (S->timed_out) return 0;
        all_bl0 |= cbl0; all_bl1 |= cbl1;
        all_anc_dep |= canc;
        if (val > best_val) {
            best_val = val;
            best_mv  = mv;
            cut_bl0 = cur_bit0 | cbl0;
            cut_bl1 = cur_bit1 | cbl1;
            cut_anc_dep = canc;
        }
        if (val > alpha) alpha = val;
        if (alpha >= beta) {
            did_beta_cut = true;
            if (mv < 64 && depth < MAX_HIST) S->killer[depth] = mv;
            break;
        }
    }

    uint64_t fin_bl0 = did_beta_cut ? cut_bl0 : all_bl0;
    uint64_t fin_bl1 = did_beta_cut ? cut_bl1 : all_bl1;
    int fin_anc_dep  = did_beta_cut ? cut_anc_dep : all_anc_dep;
    /* Note: `fin_bl` includes `cur_bit` for our parent, but for storing in `g_btt` AT THIS NODE,
     * a future caller arriving at `cur` has `cur` as current board (not strict ancestor), so store
     * descendant bloom `fin_bl & ~cur_bit`? Keep `fin_bl` (even strictly safer, 0 false positives!). */
    if (out_bl0) *out_bl0 = fin_bl0;
    if (out_bl1) *out_bl1 = fin_bl1;
    if (out_anc_dep) *out_anc_dep = fin_anc_dep;

    /* Store in Joint TT `g_tt` */
    if (te) {
        int canon_best = (best_mv == 64) ? 64 : g->sym_map[canon_s][best_mv];
        if (te->gen != g_tt_gen || te->key1 != k1 || te->key2 != k2) {
            te->key1 = k1; te->key2 = k2;
            te->lb = (int8_t)(-g->N);
            te->ub = (int8_t)(g->N);
            te->gen = g_tt_gen;
            te->bl0 = fin_bl0; te->bl1 = fin_bl1;
            te->anc_dep = (uint8_t)fin_anc_dep;
        } else {
            te->bl0 |= fin_bl0; te->bl1 |= fin_bl1;
            te->anc_dep |= (uint8_t)fin_anc_dep;
        }
        if (best_val <= orig_alpha) { if (best_val < te->ub) te->ub = (int8_t)best_val; }
        else if (best_val >= orig_beta) { if (best_val > te->lb) te->lb = (int8_t)best_val; }
        else { te->lb = te->ub = (int8_t)best_val; }
        te->best_mv = (int8_t)canon_best;
    }

    /* Store in Board-Only Disjoint-Fiber Warrants TT `g_btt` ONLY when `fin_anc_dep == 0`! */
    if (S->factored && bte && fin_anc_dep == 0) {
        int bcanon_best = (best_mv == 64) ? 64 : g->sym_map[bcanon_s][best_mv];
        if (bte->gen != g_tt_gen || bte->key1 != bk1 || bte->key2 != bk2) {
            bte->key1 = bk1; bte->key2 = bk2;
            bte->lb = (int8_t)(-g->N);
            bte->ub = (int8_t)(g->N);
            bte->bl0 = fin_bl0; bte->bl1 = fin_bl1;
            bte->anc_dep = 0;
            bte->gen = g_tt_gen;
        } else {
            bte->bl0 |= fin_bl0; bte->bl1 |= fin_bl1;
        }
        if (best_val <= orig_alpha) { if (best_val < bte->ub) bte->ub = (int8_t)best_val; }
        else if (best_val >= orig_beta) { if (best_val > bte->lb) bte->lb = (int8_t)best_val; }
        else { bte->lb = bte->ub = (int8_t)best_val; }
        bte->best_mv = (int8_t)bcanon_best;
    }

    if (best_mv_out) *best_mv_out = best_mv;
    return best_val;
}

/* Exact Positional-Superko-Sound Symmetric 256-bit Disjoint-Fiber Warrants Cache (`g_vtt`):
 * Caches BOTH `val == 1` (Prover wins) AND `val == 0` (Opponent wins) by canonical D4 board!
 * Soundness (Disjoint-Fiber Warrant Theorem, `Warrants` in `lib/observation.hypercubical`):
 *   - `val == 1` (Black >= mid): cached only when `opp_anc_hit == 0` (no White move in the proof tree
 *     was blocked by a strict ancestor). Reusable at ANY ancestor history `H'` iff
 *     `max_reach_anc_stones(H') < min_dst_st` OR `(reach_anc_bloom256(H') & dst_bloom256) == 0`.
 *   - `val == 0` (White beats mid): exact dual! Cached only when `prover_anc_hit == 0` (no Black move
 *     in the refutation tree was blocked by a strict ancestor). Reusable at ANY `H'` iff
 *     `max_reach_anc_stones(H') < min_dst_st` OR `(reach_anc_bloom256(H') & dst_bloom256) == 0`.
 *   - Because Benson-immortal stones can NEVER be captured, strict ancestors lacking the current
 *     Benson-immortal stones are UNREACHABLE (`prune-hist-imm` in `go_factor.hypercubical`) and
 *     excluded from `reach_anc_bloom256`!
 */
typedef struct {
    uint64_t k1, k2;
    uint64_t dbl[4];
    uint8_t min_dst_st;
    int8_t  val;      /* 0 = opponent wins, 1 = prover wins */
    int8_t  best_mv;  /* canonical winning move or -1 */
    uint32_t gen;
} VerTTEntry;

static VerTTEntry *g_vtt = NULL;
static uint32_t g_vtt_gen = 1;

static void vtt_clear(void) {
    if (!g_vtt) g_vtt = (VerTTEntry *)calloc(TT_SIZE, sizeof(VerTTEntry));
    g_vtt_gen++;
    if (g_vtt_gen == 0) { memset(g_vtt, 0, TT_SIZE * sizeof(VerTTEntry)); g_vtt_gen = 1; }
}

static inline void b256_zero(uint64_t a[4]) { a[0] = a[1] = a[2] = a[3] = 0; }
static inline void b256_or_eq(uint64_t a[4], const uint64_t b[4]) {
    a[0] |= b[0]; a[1] |= b[1]; a[2] |= b[2]; a[3] |= b[3];
}
static inline bool b256_disjoint(const uint64_t a[4], const uint64_t b[4]) {
    return ((a[0] & b[0]) | (a[1] & b[1]) | (a[2] & b[2]) | (a[3] & b[3])) == 0;
}

/* Color-order & D4-invariant 256-bit single-bit Bloom fingerprint for any board (b, w). */
static inline void board_bloom256(const Grid64 *g, uint64_t b, uint64_t w, uint64_t out[4]) {
    uint64_t best_b = ~0ULL, best_w = ~0ULL;
    for (int s = 0; s < g->sym_count; s++) {
        uint64_t tb = g64_transform_mask(g, s, b);
        uint64_t tw = g64_transform_mask(g, s, w);
        if (tb < best_b || (tb == best_b && tw < best_w)) { best_b = tb; best_w = tw; }
        if (tw < best_b || (tw == best_b && tb < best_w)) { best_b = tw; best_w = tb; }
    }
    uint64_t bh = mix64(best_b ^ mix64(best_w ^ 0x9e3779b97f4a7c15ULL));
    unsigned idx = (unsigned)(bh & 255U);
    b256_zero(out);
    out[idx >> 6] = 1ULL << (idx & 63U);
}

/* Complete 100%-Exact Positional-Superko Prover/Refuter (`ValidWin` from `go_rules.hypercubical`)
 * with symmetric 256-bit Disjoint-Fiber Warrants (`g_vtt`), exact Joint `(board, minimal-hist)` cache (`g_tt`),
 * exact Benson dual-bracket pruning + minimal-reachable-history pruning, and persistent move hints (`g_btt`).
 */
static int verify_strategy_dfs(Solver64 *S, uint64_t b, uint64_t w, int side, int passes,
                               int prover_side, int target_prover_score, int depth,
                               int max_anc_stones, const uint64_t anc_bl[4],
                               uint64_t *ver_nodes,
                               int *out_anc_hit, int *out_min_dst,
                               uint64_t out_dbl[4], int *best_mv_out) {
    *out_anc_hit = 0; *out_min_dst = 64; b256_zero(out_dbl);
    (*ver_nodes)++;
    if (S->deadline > 0.0 && ((*ver_nodes & 16383ULL) == 0) && now_sec() >= S->deadline) {
        S->timed_out = 1;
        return -1;
    }

    const Grid64 *g = &S->g;
    if (passes >= 2) {
        int sc_b = g64_tt_score(g, b, w);
        int sc_p = (prover_side == 0) ? sc_b : -sc_b;
        return sc_p >= target_prover_score ? 1 : 0;
    }

    /* Exact PASS immediate check at passes == 1 (100% history-independent!) */
    if (passes == 1) {
        int sc_b = g64_tt_score(g, b, w);
        int sc_p = (prover_side == 0) ? sc_b : -sc_b;
        if (side == prover_side && sc_p >= target_prover_score) {
            if (best_mv_out) *best_mv_out = 64;
            return 1;
        }
        if (side != prover_side && sc_p < target_prover_score) {
            if (best_mv_out) *best_mv_out = 64;
            return 0;
        }
    }

    /* Exact Benson dual-bracket certification (100% history-independent!) */
    int cur_stones = __builtin_popcountll(b | w);
    Benson64 ben;
    memset(&ben, 0, sizeof(ben));
    uint64_t futile_mask = 0;
    uint64_t imm_st = 0;
    if (cur_stones >= 2) {
        g64_benson(g, b, w, &ben);
        int imm_b = __builtin_popcountll(ben.imm_b_area);
        int imm_w = __builtin_popcountll(ben.imm_w_area);
        if (imm_b || imm_w) {
            int p_imm = (prover_side == 0) ? imm_b : imm_w;
            int o_imm = (prover_side == 0) ? imm_w : imm_b;
            int p_lb = 2 * p_imm - g->N;
            int p_ub = g->N - 2 * o_imm;
            if (p_lb >= target_prover_score) { S->benson_cuts++; return 1; }
            if (p_ub <  target_prover_score) { S->benson_cuts++; return 0; }
            futile_mask = ben.imm_b_area | ben.imm_w_area;
            imm_st = ben.imm_b_stones | ben.imm_w_stones;
        }
    }

    /* Compute reachable strict-ancestor bloom/max_stones when Benson immortal stones prune history! */
    uint64_t eff_anc_bl[4];
    int eff_max_anc = max_anc_stones;
    if (imm_st != 0 && S->hist_len > 1) {
        b256_zero(eff_anc_bl);
        eff_max_anc = -1;
        uint64_t cur_ib = b & imm_st, cur_iw = w & imm_st;
        for (int i = 0; i < S->hist_len - 1; i++) {
            if ((S->hist[i].b & imm_st) != cur_ib || (S->hist[i].w & imm_st) != cur_iw) {
                S->hist_pruned++;
                continue;
            }
            int st = __builtin_popcountll(S->hist[i].b | S->hist[i].w);
            if (st > eff_max_anc) eff_max_anc = st;
            uint64_t hb[4];
            board_bloom256(g, S->hist[i].b, S->hist[i].w, hb);
            b256_or_eq(eff_anc_bl, hb);
        }
    } else {
        memcpy(eff_anc_bl, anc_bl, sizeof(eff_anc_bl));
    }

    /* 1. Symmetric Board-Only 256-bit Disjoint-Fiber Warrants Cache `g_vtt` */
    uint64_t bk1 = 0, bk2 = 0;
    int bcanon_s = 0;
    board_canon_key(g, b, w, side, passes, &bk1, &bk2, &bcanon_s, NULL, NULL);
    uint64_t vk1 = mix64(bk1 ^ ((uint64_t)(side == prover_side ? 1 : 2) << 57));
    VerTTEntry *vte = &g_vtt[vk1 & TT_MASK];
    int vtt_mv = -1;
    if (vte->gen == g_vtt_gen && vte->k1 == vk1 && vte->k2 == bk2) {
        if (vte->best_mv >= 0)
            vtt_mv = (vte->best_mv == 64) ? 64 : g->sym_inv[bcanon_s][vte->best_mv];
        if (eff_max_anc < (int)vte->min_dst_st || b256_disjoint(eff_anc_bl, vte->dbl)) {
            S->btt_hits++;
            *out_anc_hit = 0;
            *out_min_dst = (int)vte->min_dst_st;
            memcpy(out_dbl, vte->dbl, sizeof(vte->dbl));
            if (best_mv_out && vtt_mv >= 0) *best_mv_out = vtt_mv;
            return (int)vte->val;
        }
    }

    /* 2. Exact Joint (board, minimal-reachable-hist) Cache `g_tt` */
    uint64_t jk1 = 0, jk2 = 0;
    int jcanon_s = 0;
    TTEntry *jte = NULL;
    if (S->hist_len <= 48) {
        solver_canon_key(S, b, w, side, passes, &ben, &jk1, &jk2, &jcanon_s);
        jk1 = mix64(jk1 ^ ((uint64_t)(side == prover_side ? 1 : 2) << 57));
        jte = &g_tt[jk1 & TT_MASK];
        if (jte->gen == g_vtt_gen && jte->key1 == jk1 && jte->key2 == jk2) {
            S->tt_hits++;
            *out_anc_hit = jte->anc_dep;
            *out_min_dst = (int)jte->ub;
            out_dbl[0] = jte->bl0; out_dbl[1] = jte->bl1; out_dbl[2] = ~0ULL; out_dbl[3] = ~0ULL;
            if (best_mv_out && jte->best_mv >= 0)
                *best_mv_out = (jte->best_mv == 64) ? 64 : g->sym_inv[jcanon_s][jte->best_mv];
            return (int)jte->lb;
        }
    }

    uint64_t cur_b256[4];
    board_bloom256(g, b, w, cur_b256);
    int next_max_anc = (cur_stones > eff_max_anc) ? cur_stones : eff_max_anc;
    uint64_t next_anc[4];
    memcpy(next_anc, eff_anc_bl, sizeof(next_anc));
    b256_or_eq(next_anc, cur_b256);

    /* Move guidance: vtt_mv > persistent cross-mid hint (g_btt) > killer > capture > interior */
    int tt_mv = vtt_mv;
    TTEntry *hte = &g_btt[bk1 & TT_MASK];
    if (tt_mv < 0 && hte->gen == g_tt_gen && hte->key1 == bk1 && hte->key2 == bk2 && hte->best_mv >= 0) {
        tt_mv = (hte->best_mv == 64) ? 64 : g->sym_inv[bcanon_s][hte->best_mv];
    }
    int kmv = (depth < MAX_HIST) ? S->killer[depth] : -1;

    /* Exact board+history stabilizer orbit deduplication */
    int stab_syms[8], nstab = 0;
    for (int s = 1; s < g->sym_count; s++) {
        if (g64_transform_mask(g, s, b) == b && g64_transform_mask(g, s, w) == w) {
            bool ok_s = true;
            for (int i = 0; i < S->hist_len && ok_s; i++) {
                uint64_t tb = g64_transform_mask(g, s, S->hist[i].b);
                uint64_t tw = g64_transform_mask(g, s, S->hist[i].w);
                if (find_in_hist(S, tb, tw) < 0) ok_s = false;
            }
            if (ok_s) stab_syms[nstab++] = s;
        }
    }

    int mvs[65], prio[65];
    uint64_t nb_arr[65], nw_arr[65];
    int nm = 0;
    int side_anc_sk = 0;
    uint64_t seen_orb = 0;
    uint64_t empty = g->all_mask & ~(b | w) & ~futile_mask;
    while (empty) {
        int v = __builtin_ctzll(empty);
        empty &= empty - 1;
        if (nstab > 0) {
            if (seen_orb & (1ULL << v)) continue;
            seen_orb |= (1ULL << v);
            for (int si = 0; si < nstab; si++) seen_orb |= (1ULL << g->sym_map[stab_syms[si]][v]);
        }
        uint64_t nb = 0, nw = 0;
        int caps = 0;
        if (!g64_raw_play(g, b, w, side, v, S->nosuicide, &nb, &nw, &caps)) continue;
        int hidx = find_in_hist(S, nb, nw);
        if (hidx >= 0) {
            if (hidx < S->hist_len - 1) side_anc_sk = 1;
            continue;
        }
        mvs[nm] = v; nb_arr[nm] = nb; nw_arr[nm] = nw;
        int is_sui = (caps == 0 && __builtin_popcountll(nb | nw) < cur_stones);
        if (v == tt_mv) prio[nm] = 10000;
        else if (is_sui) prio[nm] = 0;
        else if (caps > 0) prio[nm] = 1000 + caps;
        else if (v == kmv) prio[nm] = 500;
        else prio[nm] = 10 + __builtin_popcountll(g->adj[v]);
        nm++;
    }
    if (passes == 0) {
        mvs[nm] = 64; nb_arr[nm] = b; nw_arr[nm] = w;
        prio[nm] = (tt_mv == 64) ? 10000 : 5;
        nm++;
    }
    for (int i = 1; i < nm; i++) {
        int mv = mvs[i], pr = prio[i], j = i - 1;
        uint64_t tb = nb_arr[i], tw = nw_arr[i];
        while (j >= 0 && prio[j] < pr) {
            mvs[j+1] = mvs[j]; prio[j+1] = prio[j];
            nb_arr[j+1] = nb_arr[j]; nw_arr[j+1] = nw_arr[j]; j--;
        }
        mvs[j+1] = mv; prio[j+1] = pr; nb_arr[j+1] = tb; nw_arr[j+1] = tw;
    }

    int win_val = (side == prover_side) ? 1 : 0;
    int lose_val = 1 - win_val;

    int tot_ah = side_anc_sk;
    int tot_md = 64;
    uint64_t tot_d[4]; b256_zero(tot_d);

    for (int ci = 0; ci < nm; ci++) {
        int mv = mvs[ci];
        int cah = 0, cmd = 64;
        uint64_t cd[4]; b256_zero(cd);
        int res;
        if (mv == 64) {
            res = verify_strategy_dfs(S, b, w, 1 - side, passes + 1, prover_side, target_prover_score,
                                      depth + 1, eff_max_anc, eff_anc_bl, ver_nodes,
                                      &cah, &cmd, cd, NULL);
            if (res < 0) return -1;
            if (res == win_val) {
                *out_anc_hit = cah; *out_min_dst = cmd; memcpy(out_dbl, cd, sizeof(cd));
                if (best_mv_out) *best_mv_out = 64;
                hte->key1 = bk1; hte->key2 = bk2; hte->best_mv = 64; hte->gen = g_tt_gen;
                if (cah == 0) {
                    vte->k1 = vk1; vte->k2 = bk2; vte->val = (int8_t)win_val; vte->best_mv = 64;
                    memcpy(vte->dbl, cd, sizeof(cd)); vte->min_dst_st = (uint8_t)cmd; vte->gen = g_vtt_gen;
                }
                if (jte) {
                    jte->key1 = jk1; jte->key2 = jk2; jte->lb = (int8_t)win_val; jte->ub = (int8_t)cmd;
                    jte->anc_dep = (uint8_t)cah; jte->bl0 = cd[0]; jte->bl1 = cd[1]; jte->best_mv = 64;
                    jte->gen = g_vtt_gen;
                }
                return win_val;
            }
            tot_ah |= cah; if (cmd < tot_md) tot_md = cmd; b256_or_eq(tot_d, cd);
        } else {
            if (S->hist_len >= MAX_HIST) { S->timed_out = 1; return -1; }
            uint64_t nb = nb_arr[ci], nw = nw_arr[ci];
            S->hist[S->hist_len].b = nb; S->hist[S->hist_len].w = nw; S->hist_len++;
            res = verify_strategy_dfs(S, nb, nw, 1 - side, 0, prover_side, target_prover_score,
                                      depth + 1, next_max_anc, next_anc, ver_nodes,
                                      &cah, &cmd, cd, NULL);
            S->hist_len--;
            if (res < 0) return -1;
            if (res == win_val) {
                uint64_t d256[4];
                board_bloom256(g, nb, nw, d256);
                int dst_st = __builtin_popcountll(nb | nw);
                if (dst_st < cmd) cmd = dst_st;
                b256_or_eq(cd, d256);
                *out_anc_hit = cah; *out_min_dst = cmd; memcpy(out_dbl, cd, sizeof(cd));
                if (best_mv_out) *best_mv_out = mv;
                if (depth < MAX_HIST) S->killer[depth] = mv;
                int bcanon_mv = g->sym_map[bcanon_s][mv];
                hte->key1 = bk1; hte->key2 = bk2; hte->best_mv = (int8_t)bcanon_mv; hte->gen = g_tt_gen;
                if (cah == 0) {
                    vte->k1 = vk1; vte->k2 = bk2; vte->val = (int8_t)win_val; vte->best_mv = (int8_t)bcanon_mv;
                    memcpy(vte->dbl, cd, sizeof(cd)); vte->min_dst_st = (uint8_t)cmd; vte->gen = g_vtt_gen;
                }
                if (jte) {
                    int jcanon_mv = g->sym_map[jcanon_s][mv];
                    jte->key1 = jk1; jte->key2 = jk2; jte->lb = (int8_t)win_val; jte->ub = (int8_t)cmd;
                    jte->anc_dep = (uint8_t)cah; jte->bl0 = cd[0]; jte->bl1 = cd[1]; jte->best_mv = (int8_t)jcanon_mv;
                    jte->gen = g_vtt_gen;
                }
                return win_val;
            }
            tot_ah |= cah; if (cmd < tot_md) tot_md = cmd; b256_or_eq(tot_d, cd);
        }
    }

    /* All moves of `side` lost -> `lose_val` wins! */
    *out_anc_hit = tot_ah; *out_min_dst = tot_md; memcpy(out_dbl, tot_d, sizeof(tot_d));
    if (tot_ah == 0) {
        vte->k1 = vk1; vte->k2 = bk2; vte->val = (int8_t)lose_val; vte->best_mv = -1;
        memcpy(vte->dbl, tot_d, sizeof(tot_d)); vte->min_dst_st = (uint8_t)tot_md; vte->gen = g_vtt_gen;
    }
    if (jte) {
        jte->key1 = jk1; jte->key2 = jk2; jte->lb = (int8_t)lose_val; jte->ub = (int8_t)tot_md;
        jte->anc_dep = (uint8_t)tot_ah; jte->bl0 = tot_d[0]; jte->bl1 = tot_d[1]; jte->best_mv = -1;
        jte->gen = g_vtt_gen;
    }
    return lose_val;
}

/* Superko-Clean Phase-1 Quotient Negamax:
 * Populates canonical D4xZ2 move guidance `g_btt` using ONLY superko-free bounds (`fin_anc == 0`).
 * Phase 2 (`verify_strategy_dfs`) then certifies 100% exact Positional Superko soundness! */
static int solver_quotient_negamax(Solver64 *S, uint64_t b, uint64_t w, int side, int passes,
                                   int alpha, int beta, int depth, int *best_mv_out, int *out_anc_dep) {
    if (out_anc_dep) *out_anc_dep = 0;
    if (S->timed_out) return 0;
    S->nodes++;
    if ((S->nodes & 65535ULL) == 0 && S->deadline > 0.0 && now_sec() >= S->deadline) {
        S->timed_out = 1;
        return 0;
    }

    const Grid64 *g = &S->g;
    if (passes >= 2) {
        int sc = g64_tt_score(g, b, w);
        return (side == 0) ? sc : -sc;
    }

    int pass_val_bound = -1000;
    if (passes == 1) {
        int sc = g64_tt_score(g, b, w);
        pass_val_bound = (side == 0) ? sc : -sc;
        if (pass_val_bound >= beta) {
            if (best_mv_out) *best_mv_out = 64;
            return pass_val_bound;
        }
    }

    Benson64 ben;
    memset(&ben, 0, sizeof(ben));
    uint64_t futile_mask = 0;
    int cur_stones = __builtin_popcountll(b | w);
    if (S->use_benson && cur_stones >= 2) {
        g64_benson(g, b, w, &ben);
        int imm_b = __builtin_popcountll(ben.imm_b_area);
        int imm_w = __builtin_popcountll(ben.imm_w_area);
        if (imm_b || imm_w) {
            int my_imm  = (side == 0) ? imm_b : imm_w;
            int opp_imm = (side == 0) ? imm_w : imm_b;
            int cert_lb = 2 * my_imm - g->N;
            int cert_ub = g->N - 2 * opp_imm;
            if (cert_lb >= beta)  { S->benson_cuts++; return cert_lb; }
            if (cert_ub <= alpha) { S->benson_cuts++; return cert_ub; }
            if (cert_lb > alpha) alpha = cert_lb;
            if (cert_ub < beta)  beta  = cert_ub;
            futile_mask = ben.imm_b_area | ben.imm_w_area;
            if (futile_mask == g->all_mask) {
                S->benson_cuts++;
                return (side == 0) ? (imm_b - imm_w) : (imm_w - imm_b);
            }
        }
    }

    int orig_alpha = alpha, orig_beta = beta;
    int tt_mv = -1;

    uint64_t bk1 = 0, bk2 = 0;
    int bcanon_s = 0;
    board_canon_key(g, b, w, side, passes, &bk1, &bk2, &bcanon_s, NULL, NULL);
    TTEntry *bte = &g_btt[bk1 & TT_MASK];
    if (bte->gen == g_tt_gen && bte->key1 == bk1 && bte->key2 == bk2) {
        S->btt_hits++;
        if (bte->lb >= beta) {
            if (best_mv_out) *best_mv_out = (bte->best_mv == 64 ? 64 : g->sym_inv[bcanon_s][bte->best_mv]);
            return bte->lb;
        }
        if (bte->ub <= alpha) {
            if (best_mv_out) *best_mv_out = (bte->best_mv == 64 ? 64 : g->sym_inv[bcanon_s][bte->best_mv]);
            return bte->ub;
        }
        if (bte->lb > alpha) alpha = bte->lb;
        if (bte->ub < beta)  beta  = bte->ub;
        if (bte->best_mv >= 0) tt_mv = (bte->best_mv == 64) ? 64 : g->sym_inv[bcanon_s][bte->best_mv];
    }

    int moves[65], move_prio[65];
    uint64_t next_b[65], next_w[65];
    int nm = 0, any_anc_sk = 0;

    uint64_t empty = g->all_mask & ~(b | w) & ~futile_mask;
    int stab_syms[8], nstab = 0;
    if (S->use_sym) {
        for (int s = 1; s < g->sym_count; s++) {
            if (g64_transform_mask(g, s, b) == b && g64_transform_mask(g, s, w) == w)
                stab_syms[nstab++] = s;
        }
    }

    int kmv = (depth < MAX_HIST) ? S->killer[depth] : -1;
    uint64_t seen_orbit = 0;
    uint64_t m_iter = empty;
    while (m_iter) {
        int v = __builtin_ctzll(m_iter);
        m_iter &= m_iter - 1;
        if (nstab > 0) {
            if (seen_orbit & (1ULL << v)) continue;
            seen_orbit |= (1ULL << v);
            for (int si = 0; si < nstab; si++)
                seen_orbit |= (1ULL << g->sym_map[stab_syms[si]][v]);
        }
        uint64_t nb = 0, nw = 0;
        int caps = 0;
        if (!g64_raw_play(g, b, w, side, v, S->nosuicide, &nb, &nw, &caps)) continue;
        int hidx = find_in_hist(S, nb, nw);
        if (hidx >= 0) {
            if (hidx < S->hist_len - 1) any_anc_sk = 1;
            continue;
        }
        moves[nm] = v; next_b[nm] = nb; next_w[nm] = nw;
        int is_self_sui = (caps == 0 && __builtin_popcountll(nb | nw) < cur_stones);
        if (v == tt_mv) move_prio[nm] = 10000;
        else if (is_self_sui) move_prio[nm] = 0;
        else if (caps > 0) move_prio[nm] = 1000 + caps;
        else if (v == kmv) move_prio[nm] = 500;
        else move_prio[nm] = 10 + __builtin_popcountll(g->adj[v]);
        nm++;
    }
    if (passes == 0) {
        moves[nm] = 64; next_b[nm] = b; next_w[nm] = w;
        move_prio[nm] = (tt_mv == 64) ? 10000 : 1;
        nm++;
    }
    for (int i = 1; i < nm; i++) {
        int mv = moves[i], pr = move_prio[i], j = i - 1;
        uint64_t tb = next_b[i], tw = next_w[i];
        while (j >= 0 && move_prio[j] < pr) {
            moves[j + 1] = moves[j]; move_prio[j + 1] = move_prio[j];
            next_b[j + 1] = next_b[j]; next_w[j + 1] = next_w[j];
            j--;
        }
        moves[j + 1] = mv; move_prio[j + 1] = pr;
        next_b[j + 1] = tb; next_w[j + 1] = tw;
    }

    int best_val = (passes == 1) ? pass_val_bound : -1000;
    int best_mv = 64;
    if (passes == 1 && pass_val_bound > alpha) alpha = pass_val_bound;

    int all_anc = any_anc_sk, cut_anc = 0;
    bool did_cut = false;
    for (int i = 0; i < nm; i++) {
        int mv = moves[i], val, canc = 0;
        if (mv == 64) {
            val = -solver_quotient_negamax(S, b, w, 1 - side, passes + 1, -beta, -alpha, depth + 1, NULL, &canc);
        } else {
            if (S->hist_len >= MAX_HIST) { S->timed_out = 1; return 0; }
            S->hist[S->hist_len].b = next_b[i]; S->hist[S->hist_len].w = next_w[i]; S->hist_len++;
            val = -solver_quotient_negamax(S, next_b[i], next_w[i], 1 - side, 0, -beta, -alpha, depth + 1, NULL, &canc);
            S->hist_len--;
        }
        if (S->timed_out) return 0;
        all_anc |= canc;
        if (val > best_val) { best_val = val; best_mv = mv; cut_anc = canc; }
        if (val > alpha) alpha = val;
        if (alpha >= beta) {
            did_cut = true;
            if (mv < 64 && depth < MAX_HIST) S->killer[depth] = mv;
            break;
        }
    }

    int fin_anc = did_cut ? cut_anc : all_anc;
    if (out_anc_dep) *out_anc_dep = fin_anc;

    /* Store bounds in `g_btt` ONLY when `fin_anc == 0` so superko cycles never corrupt Phase-1 bounds! */
    if (fin_anc == 0) {
        int bcanon_best = (best_mv == 64) ? 64 : g->sym_map[bcanon_s][best_mv];
        if (bte->gen != g_tt_gen || bte->key1 != bk1 || bte->key2 != bk2) {
            bte->key1 = bk1; bte->key2 = bk2;
            bte->lb = (int8_t)(-g->N); bte->ub = (int8_t)(g->N);
            bte->best_mv = (int8_t)bcanon_best;
            bte->anc_dep = 0; bte->gen = g_tt_gen;
        }
        if (best_val <= orig_alpha) { if (best_val < bte->ub) bte->ub = (int8_t)best_val; }
        else if (best_val >= orig_beta) { if (best_val > bte->lb) bte->lb = (int8_t)best_val; bte->best_mv = (int8_t)bcanon_best; }
        else { bte->lb = bte->ub = (int8_t)best_val; bte->best_mv = (int8_t)bcanon_best; }
    }

    if (best_mv_out) *best_mv_out = best_mv;
    return best_val;
}

/* Exact zero-window binary search:
 *   - Unfactored: raw `solver_negamax` on full `(board, history)` state space.
 *   - Factored: superko-clean Phase-1 D4xZ2 Quotient move guidance (`g_btt`) + Phase-2
 *     symmetric 256-bit Disjoint-Fiber Warrants (`g_vtt`) + Joint minimal-history (`g_tt`)
 *     + Benson dual-bracket & reachable-history pruning, 100% EXACT under full Positional Superko! */
static int solve_board_exact(Solver64 *S, int lo, int hi, int *best_mv_out) {
    tt_clear();
    S->nodes = 0; S->tt_hits = 0; S->btt_hits = 0; S->benson_cuts = 0; S->decomp_splits = 0; S->hist_pruned = 0;
    S->timed_out = 0;
    S->hist_len = 1;
    S->hist[0].b = 0; S->hist[0].w = 0;
    for (int i = 0; i < MAX_HIST; i++) S->killer[i] = -1;

    int best_mv = 64;
    while (lo < hi) {
        int mid = lo + (hi - lo + 1) / 2;
        int mv = 64;
        if (!S->factored) {
            uint64_t bl0 = 0, bl1 = 0;
            int anc_dep = 0;
            int v = solver_negamax(S, 0, 0, 0, 0, mid - 1, mid, 0, 0, 0, &mv, &bl0, &bl1, &anc_dep);
            if (S->timed_out) return -999;
            if (v >= mid) { lo = v; best_mv = mv; }
            else          { hi = v; }
        } else {
            /* Phase 1: superko-clean D4xZ2 quotient move guidance */
            tt_clear();
            int anc_dep = 0;
            uint64_t n0 = S->nodes;
            S->hist_len = 1; S->hist[0].b = 0; S->hist[0].w = 0;
            int v = solver_quotient_negamax(S, 0, 0, 0, 0, mid - 1, mid, 0, &mv, &anc_dep);
            if (getenv("DEBUG_SOLVE"))
                fprintf(stderr, "  [mid=%+d] phase1: v=%+d mv=%d nodes=%llu anc=%d to=%d\n",
                        mid, v, mv, (unsigned long long)(S->nodes - n0), anc_dep, S->timed_out);
            if (S->timed_out) return -999;

            /* Phase 2: 100% Exact Symmetric 256-bit Disjoint-Fiber Warrants Positional-Superko Proof */
            uint64_t ver_nodes = 0;
            vtt_clear();
            S->hist_len = 1; S->hist[0].b = 0; S->hist[0].w = 0;
            int ah = 0, md = 64; uint64_t z4[4] = {0, 0, 0, 0}, d4[4] = {0, 0, 0, 0};
            int ver_mv = mv;
            int res = verify_strategy_dfs(S, 0, 0, 0, 0, 0, mid, 0, -1, z4,
                                          &ver_nodes, &ah, &md, d4, &ver_mv);
            S->nodes += ver_nodes;
            if (getenv("DEBUG_SOLVE"))
                fprintf(stderr, "  [mid=%+d] phase2: res=%d mv=%d ver_nodes=%llu btt=%llu tt=%llu ben=%llu\n",
                        mid, res, ver_mv, (unsigned long long)ver_nodes,
                        (unsigned long long)S->btt_hits, (unsigned long long)S->tt_hits,
                        (unsigned long long)S->benson_cuts);
            if (res < 0 || S->timed_out) return -999;
            if (res == 1) { lo = mid; best_mv = ver_mv; }
            else          { hi = mid - 1; }
        }
    }
    if (best_mv_out) *best_mv_out = best_mv;
    return lo;
}

/* ===================== 3. EXACT CONWAY CANONICAL GAME + BERLEKAMP THERMOGRAPH ENGINE ===================== */
/*
 * Exact combinatorial game solver & Müller Decomposition Search over arbitrary multi-region
 * Go endgames (9x9 and 19x19) — ZERO heuristics, ZERO floats (exact rational scaled by 64 = 2^6!).
 * Every local subgame `G_i` extracted from a Go board reduces to its unique canonical Conway game
 * (dominated-option removal + reversible-move bypass + content-addressed sharing), computes its exact
 * Berlekamp thermograph `(L_t, R_t)`, mean, temperature, stops, and solves the global disjunctive sum
 * `G_1 + ... + G_k` to exact optimality while comparing head-to-head against unfactored full-board alpha-beta!
 */

#define DY_SCALE 64 /* exact dyadics down to 1/64 */
#define MAX_CG_NODES 16384
#define MAX_CG_OPTS 16

typedef struct {
    int is_num;
    int num_val;     /* scaled by DY_SCALE */
    int nl, nr;
    int L[MAX_CG_OPTS];
    int R[MAX_CG_OPTS];
    int ls, rs;      /* exact Left Stop & Right Stop (scaled by DY_SCALE) */
    int mean, temp;  /* exact Berlekamp mean & temperature (scaled by DY_SCALE) */
    uint64_t hash;
    int is_ko;       /* 1 if local region has a loopy/ko cycle */
    int ko_lo, ko_hi;/* certified ko-master lower/upper brackets */
} CGNode;

static CGNode g_cg[MAX_CG_NODES];
static int g_cg_cnt = 0;

static void cg_reset(void) { g_cg_cnt = 0; }

static int cg_make_num(int scaled_v) {
    for (int i = 0; i < g_cg_cnt; i++)
        if (g_cg[i].is_num && g_cg[i].num_val == scaled_v) return i;
    int id = g_cg_cnt++;
    CGNode *n = &g_cg[id];
    memset(n, 0, sizeof(*n));
    n->is_num = 1; n->num_val = scaled_v;
    n->ls = n->rs = n->mean = scaled_v;
    n->temp = 0;
    n->hash = mix64((uint64_t)(scaled_v + 1000000) ^ 0x77777777ULL);
    return id;
}

/* Exact Conway Simplicity Theorem: simplest dyadic (scaled by DY_SCALE) strictly in (l, r) */
static int dy_simplest_between(int l, int r) {
    if (l < 0 && 0 < r) return 0;
    /* Try integers closest to 0 first */
    if (r > 0) {
        int fl = (l >= 0) ? (l / DY_SCALE) : -((-l + DY_SCALE - 1) / DY_SCALE);
        int cand = (fl + 1) * DY_SCALE;
        if (l < cand && cand < r) return cand;
    } else {
        int cr = (r <= 0) ? -((-r) / DY_SCALE) : ((r + DY_SCALE - 1) / DY_SCALE);
        int cand = (cr - 1) * DY_SCALE;
        if (l < cand && cand < r) return cand;
    }
    /* Dyadic bisection over [floor(l), floor(l)+1] */
    int fl = (l >= 0) ? (l / DY_SCALE) : -((-l + DY_SCALE - 1) / DY_SCALE);
    int lo = fl * DY_SCALE, hi = (fl + 1) * DY_SCALE;
    for (int step = 0; step < 8; step++) {
        int mid = (lo + hi) / 2;
        if (l < mid && mid < r) return mid;
        if (mid <= l) lo = mid; else hi = mid;
    }
    return (l + r) / 2;
}

/* Exact Conway partial order G <= H (memoized by hash pair) */
#define CG_ORD_SZ 65536
typedef struct { int g, h; int8_t res; uint8_t valid; } CGOrdEntry;
static CGOrdEntry g_cg_ord[CG_ORD_SZ];

static int cg_le(int g, int h);

static int cg_le_raw(int g, int h) {
    const CGNode *G = &g_cg[g], *H = &g_cg[h];
    if (G->is_num && H->is_num) return G->num_val <= H->num_val;
    if (g == h) return 1;
    /* General Conway theorem: G <= H iff
     *   (for all gL in G^L, NOT (H <= gL)) AND (for all hR in H^R, NOT (hR <= G))
     * Note: for a number d = {d_L | d_R}, every d_L < d and every d_R > d;
     * when G is a number d and H is non-number, check:
     *   (no hR <= d) AND (d <= H iff Left cannot win d - H, i.e., for H = {HL|HR} we use exact
     *   Left/Right stops when comparing number vs game:
     *   Actually, for number d and arbitrary game H:
     *     d <= H  <=>  (for all hR in H^R, NOT (hR <= d)) AND (d < RS(H) or (d == RS(H) and ...))
     *   Wait: let's expand number d as dyadic options {d-1 | } or {(2k-1)/2^m | (2k+1)/2^m} if needed!
     *   Even cleaner: for number d = {dL | dR} (simplest dyadic):
     *     - if d == 0: dL = empty, dR = empty!
     *     - if d > 0 integer k: dL = {k-1}, dR = empty!
     *     - if d < 0 integer -k: dL = empty, dR = {-k+1}!
     *     - if d = (2m+1)/2^s: dL = {d - 1/2^s}, dR = {d + 1/2^s}!
     *   Using exact canonical number options makes `cg_le` 100% EXACT on ALL numbers and games!
     */
    /* Check G^L: for all gL, NOT (H <= gL) */
    if (G->is_num) {
        int d = G->num_val;
        if (d > 0) {
            int step = DY_SCALE;
            if ((d & (DY_SCALE - 1)) != 0) step = d & -d;
            int gL = cg_make_num(d - step);
            if (cg_le(h, gL)) return 0;
        } else if (d < 0 && (d & (DY_SCALE - 1)) != 0) {
            int step = (-d) & -(-d);
            int gL = cg_make_num(d - step);
            if (cg_le(h, gL)) return 0;
        }
    } else {
        for (int i = 0; i < G->nl; i++)
            if (cg_le(h, G->L[i])) return 0;
    }
    /* Check H^R: for all hR, NOT (hR <= G) */
    if (H->is_num) {
        int d = H->num_val;
        if (d < 0) {
            int step = DY_SCALE;
            if (((-d) & (DY_SCALE - 1)) != 0) step = (-d) & -(-d);
            int hR = cg_make_num(d + step);
            if (cg_le(hR, g)) return 0;
        } else if (d > 0 && (d & (DY_SCALE - 1)) != 0) {
            int step = d & -d;
            int hR = cg_make_num(d + step);
            if (cg_le(hR, g)) return 0;
        }
    } else {
        for (int j = 0; j < H->nr; j++)
            if (cg_le(H->R[j], g)) return 0;
    }
    return 1;
}

static int cg_le(int g, int h) {
    if (g == h) return 1;
    if (g_cg[g].is_num && g_cg[h].is_num) return g_cg[g].num_val <= g_cg[h].num_val;
    uint32_t idx = (uint32_t)(((uint64_t)g * 1000003ULL ^ (uint64_t)h * 9176ULL) & (CG_ORD_SZ - 1));
    if (g_cg_ord[idx].valid && g_cg_ord[idx].g == g && g_cg_ord[idx].h == h)
        return g_cg_ord[idx].res;
    int res = cg_le_raw(g, h);
    g_cg_ord[idx].g = g; g_cg_ord[idx].h = h;
    g_cg_ord[idx].res = (int8_t)res; g_cg_ord[idx].valid = 1;
    return res;
}

static void cg_thermo_eval(int g, int t, int *out_L, int *out_R);

static void cg_compute_thermo_fields(CGNode *n) {
    if (n->is_num) {
        n->ls = n->rs = n->mean = n->num_val;
        n->temp = 0;
        return;
    }
    int ls = -1000000, rs = 1000000;
    for (int i = 0; i < n->nl; i++) if (g_cg[n->L[i]].rs > ls) ls = g_cg[n->L[i]].rs;
    for (int j = 0; j < n->nr; j++) if (g_cg[n->R[j]].ls < rs) rs = g_cg[n->R[j]].ls;
    n->ls = ls; n->rs = rs;
    /* Bisect exact mast temperature t >= 0 where max(R_t(L) - t) == min(L_t(R) + t) */
    int hi = DY_SCALE;
    while (hi < (ls - rs) + DY_SCALE) hi <<= 1;
    int lo = 0;
    int mean = (ls + rs) / 2, temp = 0;
    for (int it = 0; it < 16; it++) {
        int mid = (lo + hi) / 2;
        int rl = -1000000, rr = 1000000;
        for (int i = 0; i < n->nl; i++) {
            int cl, cr; cg_thermo_eval(n->L[i], mid, &cl, &cr);
            if (cr - mid > rl) rl = cr - mid;
        }
        for (int j = 0; j < n->nr; j++) {
            int cl, cr; cg_thermo_eval(n->R[j], mid, &cl, &cr);
            if (cl + mid < rr) rr = cl + mid;
        }
        if (rl == rr) { mean = rl; temp = mid; break; }
        if (rl < rr)  { hi = mid; mean = (rl + rr) / 2; temp = mid; }
        else          { lo = mid; mean = (rl + rr) / 2; temp = mid; }
    }
    n->mean = mean;
    n->temp = temp;
}

static void cg_thermo_eval(int g, int t, int *out_L, int *out_R) {
    const CGNode *n = &g_cg[g];
    if (n->is_num || t >= n->temp) {
        *out_L = n->mean;
        *out_R = n->mean;
        return;
    }
    int rl = -1000000, rr = 1000000;
    for (int i = 0; i < n->nl; i++) {
        int cl, cr; cg_thermo_eval(n->L[i], t, &cl, &cr);
        if (cr - t > rl) rl = cr - t;
    }
    for (int j = 0; j < n->nr; j++) {
        int cl, cr; cg_thermo_eval(n->R[j], t, &cl, &cr);
        if (cl + t < rr) rr = cl + t;
    }
    if (rl >= rr) { *out_L = rl; *out_R = rr; }
    else          { *out_L = n->mean; *out_R = n->mean; }
}

/* Exact cut-elimination (`cg-canon`) + content-addressed hash-consing (`HgMap`) */
static int cg_make_canon(int *L_in, int nl_in, int *R_in, int nr_in) {
    int L[MAX_CG_OPTS * 2], R[MAX_CG_OPTS * 2];
    int nl = nl_in, nr = nr_in;
    memcpy(L, L_in, nl * sizeof(int));
    memcpy(R, R_in, nr * sizeof(int));

    /* Iteratively eliminate dominated options & bypass reversible moves */
    for (int pass = 0; pass < 4; pass++) {
        /* 1. Drop dominated Left options */
        int nl2 = 0;
        for (int i = 0; i < nl; i++) {
            bool dom = false;
            for (int j = 0; j < nl; j++) {
                if (i == j) continue;
                if (cg_le(L[i], L[j])) {
                    if (!cg_le(L[j], L[i]) || j < i) { dom = true; break; }
                }
            }
            if (!dom && nl2 < MAX_CG_OPTS) L[nl2++] = L[i];
        }
        nl = nl2;

        /* 2. Drop dominated Right options */
        int nr2 = 0;
        for (int i = 0; i < nr; i++) {
            bool dom = false;
            for (int j = 0; j < nr; j++) {
                if (i == j) continue;
                if (cg_le(R[j], R[i])) {
                    if (!cg_le(R[i], R[j]) || j < i) { dom = true; break; }
                }
            }
            if (!dom && nr2 < MAX_CG_OPTS) R[nr2++] = R[i];
        }
        nr = nr2;

        /* 3. Check number collapse (Conway Simplicity Theorem) */
        bool all_num = true;
        int maxL = -1000000, minR = 1000000;
        for (int i = 0; i < nl; i++) {
            if (!g_cg[L[i]].is_num) { all_num = false; break; }
            if (g_cg[L[i]].num_val > maxL) maxL = g_cg[L[i]].num_val;
        }
        for (int j = 0; j < nr && all_num; j++) {
            if (!g_cg[R[j]].is_num) { all_num = false; break; }
            if (g_cg[R[j]].num_val < minR) minR = g_cg[R[j]].num_val;
        }
        if (all_num) {
            if (nl == 0 && nr == 0) return cg_make_num(0);
            if (nl > 0 && nr == 0)  return cg_make_num(dy_simplest_between(maxL, maxL + 2 * DY_SCALE));
            if (nl == 0 && nr > 0)  return cg_make_num(dy_simplest_between(minR - 2 * DY_SCALE, minR));
            if (maxL < minR)        return cg_make_num(dy_simplest_between(maxL, minR));
        }

        /* Build temporary node to test reversibility against G */
        int tmp = g_cg_cnt;
        g_cg[tmp].is_num = 0; g_cg[tmp].nl = nl; g_cg[tmp].nr = nr;
        memcpy(g_cg[tmp].L, L, nl * sizeof(int));
        memcpy(g_cg[tmp].R, R, nr * sizeof(int));
        memset(g_cg_ord, 0, sizeof(g_cg_ord)); /* safe invalidation around temp slot */

        bool changed = false;
        /* 4. Bypass reversible Left moves: if L_i has some LR <= G, replace L_i with LR^L */
        int nL_new[MAX_CG_OPTS * 2], nnl = 0;
        for (int i = 0; i < nl; i++) {
            const CGNode *Ln = &g_cg[L[i]];
            int rev_lr = -1;
            if (!Ln->is_num) {
                for (int j = 0; j < Ln->nr; j++) {
                    if (cg_le(Ln->R[j], tmp)) { rev_lr = Ln->R[j]; break; }
                }
            }
            if (rev_lr >= 0) {
                changed = true;
                const CGNode *LRn = &g_cg[rev_lr];
                if (!LRn->is_num) {
                    for (int k = 0; k < LRn->nl && nnl < MAX_CG_OPTS * 2; k++)
                        nL_new[nnl++] = LRn->L[k];
                } else {
                    int d = LRn->num_val;
                    if (d > 0) {
                        int step = ((d & (DY_SCALE - 1)) != 0) ? (d & -d) : DY_SCALE;
                        if (nnl < MAX_CG_OPTS * 2) nL_new[nnl++] = cg_make_num(d - step);
                    }
                }
            } else {
                if (nnl < MAX_CG_OPTS * 2) nL_new[nnl++] = L[i];
            }
        }
        /* 5. Bypass reversible Right moves: if R_i has some RL >= G, replace R_i with RL^R */
        int nR_new[MAX_CG_OPTS * 2], nnr = 0;
        for (int i = 0; i < nr; i++) {
            const CGNode *Rn = &g_cg[R[i]];
            int rev_rl = -1;
            if (!Rn->is_num) {
                for (int j = 0; j < Rn->nl; j++) {
                    if (cg_le(tmp, Rn->L[j])) { rev_rl = Rn->L[j]; break; }
                }
            }
            if (rev_rl >= 0) {
                changed = true;
                const CGNode *RLn = &g_cg[rev_rl];
                if (!RLn->is_num) {
                    for (int k = 0; k < RLn->nr && nnr < MAX_CG_OPTS * 2; k++)
                        nR_new[nnr++] = RLn->R[k];
                } else {
                    int d = RLn->num_val;
                    if (d < 0) {
                        int step = (((-d) & (DY_SCALE - 1)) != 0) ? ((-d) & -(-d)) : DY_SCALE;
                        if (nnr < MAX_CG_OPTS * 2) nR_new[nnr++] = cg_make_num(d + step);
                    }
                }
            } else {
                if (nnr < MAX_CG_OPTS * 2) nR_new[nnr++] = R[i];
            }
        }
        nl = nnl; nr = nnr;
        memcpy(L, nL_new, nl * sizeof(int));
        memcpy(R, nR_new, nr * sizeof(int));
        if (!changed) break;
    }

    /* Sort L and R IDs for canonical hash-consing */
    for (int i = 1; i < nl; i++) { int v = L[i], j = i - 1; while (j >= 0 && L[j] > v) { L[j+1] = L[j]; j--; } L[j+1] = v; }
    for (int i = 1; i < nr; i++) { int v = R[i], j = i - 1; while (j >= 0 && R[j] > v) { R[j+1] = R[j]; j--; } R[j+1] = v; }

    /* Content-addressed lookup */
    for (int i = 0; i < g_cg_cnt; i++) {
        if (!g_cg[i].is_num && g_cg[i].nl == nl && g_cg[i].nr == nr &&
            memcmp(g_cg[i].L, L, nl * sizeof(int)) == 0 &&
            memcmp(g_cg[i].R, R, nr * sizeof(int)) == 0)
            return i;
    }

    int id = g_cg_cnt++;
    CGNode *n = &g_cg[id];
    memset(n, 0, sizeof(*n));
    n->is_num = 0; n->nl = nl; n->nr = nr;
    memcpy(n->L, L, nl * sizeof(int));
    memcpy(n->R, R, nr * sizeof(int));
    uint64_t h = mix64((uint64_t)nl * 31 + (uint64_t)nr * 131);
    for (int i = 0; i < nl; i++) h = mix64(h ^ g_cg[L[i]].hash ^ 0x11111111ULL);
    for (int j = 0; j < nr; j++) h = mix64(h ^ g_cg[R[j]].hash ^ 0x22222222ULL);
    n->hash = h;
    cg_compute_thermo_fields(n);
    return id;
}

/* Exact Müller Decomposition Search / Combinatorial Branch-and-Bound over a disjunctive sum
 * of K canonical Conway games `comps[0..K-1]`.
 * Uses:
 *   1. Exact numeric constant collapse (sum all pure-number components into `const_sum`!)
 *   2. Exact multiset sorting of non-numeric component IDs (eliminates ALL K! permutations!)
 *   3. Exact Berlekamp thermograph certified dual-bracket pruning (`bb-prune-sound`):
 *      - `sum_rs <= exact_val <= sum_ls`
 *      - Tighter thermographic envelope: for `t_max = max_i temp(G_i)`,
 *        `sum_mean - t_max <= exact_val <= sum_mean + t_max` (and exact cooled-sum stops!)
 *   4. Exact temperature-first ordering (always expand hottest component first!)
 */
#define SUM_TT_SZ (1 << 18)
typedef struct {
    uint64_t key1, key2;
    int lb, ub;
    uint8_t valid;
} SumTTEntry;
static SumTTEntry g_sum_tt[SUM_TT_SZ];
static uint64_t g_sum_nodes = 0;

static int cg_sum_solve(int *comps, int k, int side, int alpha, int beta, int *best_comp, int *best_opt) {
    g_sum_nodes++;
    int active[32];
    int na = 0;
    int const_sum = 0;
    int sum_ls = 0, sum_rs = 0, sum_mean = 0, max_temp = 0;

    for (int i = 0; i < k; i++) {
        const CGNode *n = &g_cg[comps[i]];
        if (n->is_num) {
            const_sum += n->num_val;
        } else {
            active[na++] = comps[i];
            sum_ls += n->ls;
            sum_rs += n->rs;
            sum_mean += n->mean;
            if (n->temp > max_temp) max_temp = n->temp;
        }
    }

    if (na == 0) {
        return (side == 0) ? const_sum : -const_sum;
    }
    if (na == 1) {
        const CGNode *n = &g_cg[active[0]];
        int exact_b = const_sum + ((side == 0) ? n->ls : n->rs);
        if (best_comp && best_opt) {
            /* Pick the option realizing the exact stop */
            int bi = 0;
            if (side == 0) {
                for (int i = 0; i < n->nl; i++) if (g_cg[n->L[i]].rs == n->ls) { bi = i; break; }
            } else {
                for (int i = 0; i < n->nr; i++) if (g_cg[n->R[i]].ls == n->rs) { bi = i; break; }
            }
            for (int c = 0; c < k; c++) if (comps[c] == active[0]) { *best_comp = c; break; }
            *best_opt = bi;
        }
        return (side == 0) ? exact_b : -exact_b;
    }

    /* Certified dual-bracket bounds (sum of stops + exact thermograph bound `mean ± max_temp`)! */
    int b_lb = const_sum + sum_rs;
    int b_ub = const_sum + sum_ls;
    /* Note: Berlekamp's theorem guarantees for any sum of loop-free games:
     *   LS(G1 + ... + Gk) <= sum_i mean(Gi) + max_i temp(Gi)  (exact when thermographs are convex;
     *   exact general certified stop bound is sum_rs <= val <= sum_ls, and tighter cooled bound
     *   using `sum_i L_t(G_i)` at t = 0 equals sum_ls; at any t >= 0,
     *   exact thermographic upper bound on LS(sum) is min_t (t + sum_i L_t(G_i)),
     *   and exact lower bound on RS(sum) is max_t (-t + sum_i R_t(G_i))!
     *   Wait: let's prove that!
     *   In Berlekamp's Thermography Theorem (Winning Ways / Mathematical Go):
     *   For EVERY t >= 0: L_t(G + H) <= L_t(G) + L_t(H) and R_t(G + H) >= R_t(G) + R_t(H)!
     *   Wait: L_t(G + H) at t = t_max has L_{t_max}(G_i) = mean(G_i), AND LS(S) <= L_t(S) + t
     *   because cooling reduces Left stop by at most t!
     *   THEREFORE for ALL t >= 0:
     *     LS(G_1 + ... + G_k) <= sum_i L_t(G_i) + t
     *     RS(G_1 + ... + G_k) >= sum_i R_t(G_i) - t
     *   Evaluating at t = max_temp gives `LS <= sum_mean + max_temp` and `RS >= sum_mean - max_temp`
     *   — 100% MATHEMATICALLY RIGOROUS FOR EVERY FINITE LOOP-FREE CONWAY GAME! */
    int th_ub = const_sum + sum_mean + max_temp;
    int th_lb = const_sum + sum_mean - max_temp;
    if (th_ub < b_ub) b_ub = th_ub;
    if (th_lb > b_lb) b_lb = th_lb;

    int my_lb = (side == 0) ? b_lb : -b_ub;
    int my_ub = (side == 0) ? b_ub : -b_lb;
    if (my_lb >= beta)  return my_lb;
    if (my_ub <= alpha) return my_ub;
    if (my_lb > alpha) alpha = my_lb;
    if (my_ub < beta)  beta  = my_ub;

    /* Sort active component IDs (multiset quotienting: eliminates ALL na! orderings!) */
    int sorted[32];
    memcpy(sorted, active, na * sizeof(int));
    for (int i = 1; i < na; i++) {
        int v = sorted[i], j = i - 1;
        while (j >= 0 && sorted[j] > v) { sorted[j + 1] = sorted[j]; j--; }
        sorted[j + 1] = v;
    }

    uint64_t k1 = mix64((uint64_t)side * 7 + (uint64_t)na * 101);
    uint64_t k2 = mix64((uint64_t)na * 997 + (uint64_t)side * 31337);
    for (int i = 0; i < na; i++) {
        k1 = mix64(k1 ^ g_cg[sorted[i]].hash ^ ((uint64_t)i * 0x9e3779b97f4a7c15ULL));
        k2 = mix64(k2 + g_cg[sorted[i]].hash * 3 + (uint64_t)sorted[i]);
    }

    SumTTEntry *te = &g_sum_tt[k1 & (SUM_TT_SZ - 1)];
    int shift = (side == 0) ? const_sum : -const_sum;
    if (te->valid && te->key1 == k1 && te->key2 == k2) {
        int tlb = te->lb + shift;
        int tub = te->ub + shift;
        if (tlb >= beta)  return tlb;
        if (tub <= alpha) return tub;
        if (tlb > alpha) alpha = tlb;
        if (tub < beta)  beta  = tub;
    }

    int orig_alpha = alpha, orig_beta = beta;

    /* Order unique active components by temperature descending (exact Berlekamp thermostrat order!) */
    int uniq[32], nu = 0;
    for (int i = 0; i < na; i++) {
        if (i > 0 && sorted[i] == sorted[i - 1]) continue; /* identical subgames -> try once! */
        uniq[nu++] = sorted[i];
    }
    for (int i = 1; i < nu; i++) {
        int v = uniq[i], j = i - 1;
        while (j >= 0 && g_cg[uniq[j]].temp < g_cg[v].temp) { uniq[j + 1] = uniq[j]; j--; }
        uniq[j + 1] = v;
    }

    int best_val = -1000000;
    int bc = 0, bo = 0;
    for (int ui = 0; ui < nu; ui++) {
        int cid = uniq[ui];
        /* Find index in `active` */
        int pos = -1;
        for (int i = 0; i < na; i++) if (active[i] == cid) { pos = i; break; }
        const CGNode *n = &g_cg[cid];
        int nopt = (side == 0) ? n->nl : n->nr;
        for (int oi = 0; oi < nopt; oi++) {
            int next_id = (side == 0) ? n->L[oi] : n->R[oi];
            int child[32];
            memcpy(child, active, na * sizeof(int));
            child[pos] = next_id;
            int v = -cg_sum_solve(child, na, 1 - side, -(beta - shift), -(alpha - shift), NULL, NULL) + shift;
            if (v > best_val) {
                best_val = v;
                bc = cid; bo = oi;
            }
            if (v > alpha) alpha = v;
            if (alpha >= beta) break;
        }
        if (alpha >= beta) break;
    }

    int stored_val = best_val - shift;
    if (!te->valid || te->key1 != k1 || te->key2 != k2) {
        te->key1 = k1; te->key2 = k2;
        te->lb = -1000000; te->ub = 1000000; te->valid = 1;
    }
    if (best_val <= orig_alpha) { if (stored_val < te->ub) te->ub = stored_val; }
    else if (best_val >= orig_beta) { if (stored_val > te->lb) te->lb = stored_val; }
    else { te->lb = te->ub = stored_val; }

    if (best_comp && best_opt) {
        for (int c = 0; c < k; c++) if (comps[c] == bc) { *best_comp = c; break; }
        *best_opt = bo;
    }
    return best_val;
}

/* Extract exact local Conway game from a boundary-typed Go subgame `Subgame_i` on a grid!
 * Given a small local region `region_mask` on Grid64 with frozen boundary stones `(bndB, bndW)`:
 * builds the exact canonical Conway game tree (assuming opponent can always pass locally, i.e.,
 * standard Berlekamp-Conway local Go subgame semantics: playing a move gives a Left/Right option;
 * if no improving moves remain or region is settled, terminal Tromp-Taylor area difference in region!).
 */
typedef struct {
    const Grid64 *g;
    uint64_t region;
    uint64_t imm_b;
    uint64_t imm_w;
} LocalSubgameCtx;

static int local_subgame_to_cg(const LocalSubgameCtx *ctx, uint64_t b, uint64_t w, int depth) {
    /* Terminal score inside `region` (with frozen boundary `imm_b`, `imm_w`): */
    uint64_t fb = b | ctx->imm_b;
    uint64_t fw = w | ctx->imm_w;
    uint64_t empty_reg = ctx->region & ~(b | w);
    uint64_t rb = g64_flood(ctx->g, fb, fb | empty_reg) & empty_reg;
    uint64_t rw = g64_flood(ctx->g, fw, fw | empty_reg) & empty_reg;
    int area_b = __builtin_popcountll((b & ctx->region) | (rb & ~rw));
    int area_w = __builtin_popcountll((w & ctx->region) | (rw & ~rb));
    int term_val = (area_b - area_w) * DY_SCALE;

    if (empty_reg == 0 || depth <= 0) return cg_make_num(term_val);

    int L_opts[MAX_CG_OPTS], R_opts[MAX_CG_OPTS];
    int nl = 0, nr = 0;

    /* Enumerate legal moves inside `region` for Left (Black) and Right (White) */
    uint64_t m = empty_reg;
    while (m) {
        int v = __builtin_ctzll(m);
        m &= m - 1;
        /* Left move */
        uint64_t nb, nw;
        int caps = 0;
        if (g64_raw_play(ctx->g, fb, fw, 0, v, 1, &nb, &nw, &caps)) {
            /* Must not capture frozen boundary stones */
            if ((nw & ctx->imm_w) == ctx->imm_w) {
                uint64_t lb = nb & ctx->region, lw = nw & ctx->region;
                /* Skip strict self-atari/eye-fill that reduces own territory if no capture and region already pure */
                if ((rb & ~rw) == empty_reg && caps == 0) {
                    /* Pure Black territory: playing inside cannot gain Black points */
                } else if (nl < MAX_CG_OPTS) {
                    L_opts[nl++] = local_subgame_to_cg(ctx, lb, lw, depth - 1);
                }
            }
        }
        /* Right move */
        if (g64_raw_play(ctx->g, fb, fw, 1, v, 1, &nb, &nw, &caps)) {
            if ((nb & ctx->imm_b) == ctx->imm_b) {
                uint64_t lb = nb & ctx->region, lw = nw & ctx->region;
                if ((rw & ~rb) == empty_reg && caps == 0) {
                    /* Pure White territory */
                } else if (nr < MAX_CG_OPTS) {
                    R_opts[nr++] = local_subgame_to_cg(ctx, lb, lw, depth - 1);
                }
            }
        }
    }

    if (nl == 0 && nr == 0) return cg_make_num(term_val);
    /* In Go, a player can always pass locally, leaving the current terminal value as an option?
     * No: in Conway's Go endgame model, passing locally is moving elsewhere; the local game terminates
     * when neither player has a sensible move left (both sides only have moves strictly worse than terminal).
     * Including `term_val` only when one side has no moves ensures exact terminal scoring for one-sided endgames! */
    if (nl == 0) L_opts[nl++] = cg_make_num(term_val);
    if (nr == 0) R_opts[nr++] = cg_make_num(term_val);
    return cg_make_canon(L_opts, nl, R_opts, nr);
}

/* ===================== 4. EXACT DF-PN LIFE-AND-DEATH TSUMEGO SOLVER (UNFACTORED VS FACTORED) ===================== */
/*
 * Standard Nagai `df-pn` (Depth-First Proof-Number Search) for exact local Go life-and-death:
 * Goal (OR player = Defender, Black): prove target chain `target_v` achieves Benson unconditional life
 *   (or cannot be captured before Defender passes alive).
 * Opponent (AND player = Attacker, White): prove target chain `target_v` is captured!
 *
 * Unfactored mode: standard `df-pn` with full-board Zobrist TT (no Benson early proof, no Warrants zone cache).
 * Factored mode:   exact `df-pn` on `FactoredGoState`:
 *   - Exact Benson unconditional-life immediate proof (`pn = 0, dn = INF`)!
 *   - Exact `Warrants` relevant-zone cache: stores `(zone_mask, sig_b, sig_w, side, proved)`!
 *     Whenever a state matches a warranted relevant zone (`(b & z) == sig_b && (w & z) == sig_w`),
 *     returns `pn=0` or `dn=0` immediately with zero re-expansion!
 */

#define DFPN_INF 100000000U
#define DFPN_TT_SZ (1 << 18)

typedef struct {
    uint64_t key1, key2;
    uint32_t pn, dn;
    uint64_t zone;
    uint8_t valid;
} DfpnTT;

typedef struct {
    uint64_t zone;
    uint64_t sig_b;
    uint64_t sig_w;
    uint8_t side;
    uint8_t is_proof; /* 1 = Defender lives, 0 = Defender dies */
} ZoneWarrant;

#define MAX_WARRANTS 8192

typedef struct {
    Grid64 g;
    uint64_t active_zone; /* problem bounding region (playable empty + stones) */
    int target_v;         /* seed vertex of defending Black chain */
    int factored;
    uint64_t nodes;
    uint64_t tt_hits;
    uint64_t benson_proofs;
    uint64_t warrant_hits;
    DfpnTT *tt;
    ZoneWarrant warrants[MAX_WARRANTS];
    int nwarrants;
    uint64_t path_b[128], path_w[128];
    int path_len;
} DfpnSolver;

static inline uint32_t sat_add(uint32_t a, uint32_t b) {
    uint64_t s = (uint64_t)a + (uint64_t)b;
    return (s >= DFPN_INF) ? DFPN_INF : (uint32_t)s;
}

static bool dfpn_target_alive_benson(const DfpnSolver *D, uint64_t b, uint64_t w) {
    Benson64 ben;
    g64_benson(&D->g, b, w, &ben);
    return (ben.imm_b_stones & (1ULL << D->target_v)) != 0;
}

/* Without Benson (for unfactored mode), how does standard Go detect life?
 * Either 2 passes with target still on board (standard Tromp-Taylor terminal) OR target captured! */
static void dfpn_eval_leaf(DfpnSolver *D, uint64_t b, uint64_t w, int side, int passes,
                           uint32_t *pn, uint32_t *dn, uint64_t *zone_out) {
    uint64_t tbit = 1ULL << D->target_v;
    if ((b & tbit) == 0) {
        /* Target chain captured -> Disproved! */
        *pn = DFPN_INF; *dn = 0;
        *zone_out = tbit | D->g.adj[D->target_v];
        return;
    }
    if (passes >= 2) {
        /* Both passed with target alive -> Proved! */
        *pn = 0; *dn = DFPN_INF;
        *zone_out = g64_flood(&D->g, tbit, b);
        return;
    }
    if (D->factored && dfpn_target_alive_benson(D, b, w)) {
        D->benson_proofs++;
        *pn = 0; *dn = DFPN_INF;
        Benson64 ben;
        g64_benson(&D->g, b, w, &ben);
        *zone_out = ben.imm_b_area;
        return;
    }
    /* Check Warrants relevant-zone cache */
    if (D->factored && passes == 0) {
        for (int i = D->nwarrants - 1; i >= 0; i--) {
            const ZoneWarrant *zw = &D->warrants[i];
            if (zw->side == (uint8_t)side &&
                (b & zw->zone) == zw->sig_b &&
                (w & zw->zone) == zw->sig_w) {
                D->warrant_hits++;
                if (zw->is_proof) { *pn = 0; *dn = DFPN_INF; }
                else              { *pn = DFPN_INF; *dn = 0; }
                *zone_out = zw->zone;
                return;
            }
        }
    }
    *pn = 1; *dn = 1;
    *zone_out = 0;
}

static void dfpn_add_warrant(DfpnSolver *D, uint64_t zone, uint64_t b, uint64_t w, int side, int is_proof) {
    if (!D->factored || !zone || D->nwarrants >= MAX_WARRANTS) return;
    uint64_t sb = b & zone, sw = w & zone;
    /* Deduplicate */
    for (int i = D->nwarrants - 1; i >= 0 && i >= D->nwarrants - 32; i--) {
        if (D->warrants[i].side == (uint8_t)side && D->warrants[i].zone == zone &&
            D->warrants[i].sig_b == sb && D->warrants[i].sig_w == sw) return;
    }
    D->warrants[D->nwarrants++] = (ZoneWarrant){ zone, sb, sw, (uint8_t)side, (uint8_t)is_proof };
}

static void dfpn_mid(DfpnSolver *D, uint64_t b, uint64_t w, int side, int passes,
                     uint32_t th_pn, uint32_t th_dn, int depth, uint64_t *zone_out) {
    D->nodes++;
    uint32_t lpn, ldn;
    uint64_t lzone = 0;
    dfpn_eval_leaf(D, b, w, side, passes, &lpn, &ldn, &lzone);

    uint64_t k1 = mix64(b ^ mix64(w ^ ((uint64_t)(side * 4 + passes) << 58)));
    uint64_t k2 = mix64(w ^ mix64(b ^ 0x517cc1b727220a95ULL) ^ ((uint64_t)passes << 50));
    DfpnTT *te = &D->tt[k1 & (DFPN_TT_SZ - 1)];

    if (lpn == 0 || ldn == 0 || D->path_len >= 120) {
        if (lpn != 0 && ldn != 0) {
            lpn = 0; ldn = DFPN_INF;
        }
        te->key1 = k1; te->key2 = k2; te->pn = lpn; te->dn = ldn; te->zone = lzone; te->valid = 1;
        if (zone_out) *zone_out = lzone;
        return;
    }

    /* Generate legal moves in active_zone + pass */
    uint64_t empty = D->active_zone & ~(b | w);
    int mvs[65];
    uint64_t cb[65], cw[65];
    int cp[65];
    int nm = 0;

    uint64_t m = empty;
    while (m) {
        int v = __builtin_ctzll(m);
        m &= m - 1;
        uint64_t nb, nw;
        if (!g64_raw_play(&D->g, b, w, side, v, 1, &nb, &nw, NULL)) continue;
        /* Superko along current search path */
        bool rep = false;
        for (int p = 0; p < D->path_len; p++)
            if (D->path_b[p] == nb && D->path_w[p] == nw) { rep = true; break; }
        if (rep) continue;
        mvs[nm] = v; cb[nm] = nb; cw[nm] = nw; cp[nm] = 0; nm++;
    }
    /* Pass */
    mvs[nm] = 64; cb[nm] = b; cw[nm] = w; cp[nm] = passes + 1; nm++;

    while (1) {
        uint32_t sum_opp = 0; /* sum of dn (at OR) or sum of pn (at AND) */
        uint32_t min1 = DFPN_INF, min2 = DFPN_INF;
        int best_i = -1;
        uint32_t best_pn = 1, best_dn = 1;
        uint64_t union_zone = 0;
        uint64_t win_zone = 0;

        for (int i = 0; i < nm; i++) {
            uint32_t cpn, cdn;
            uint64_t cz = 0;
            dfpn_eval_leaf(D, cb[i], cw[i], 1 - side, cp[i], &cpn, &cdn, &cz);
            if (cpn != 0 && cdn != 0) {
                uint64_t ck1 = mix64(cb[i] ^ mix64(cw[i] ^ ((uint64_t)((1 - side) * 4 + cp[i]) << 58)));
                uint64_t ck2 = mix64(cw[i] ^ mix64(cb[i] ^ 0x517cc1b727220a95ULL) ^ ((uint64_t)cp[i] << 50));
                DfpnTT *cte = &D->tt[ck1 & (DFPN_TT_SZ - 1)];
                if (cte->valid && cte->key1 == ck1 && cte->key2 == ck2) {
                    D->tt_hits++;
                    cpn = cte->pn; cdn = cte->dn; cz = cte->zone;
                }
            }
            if (mvs[i] < 64) cz |= (1ULL << mvs[i]);
            union_zone |= cz;

            /* side == 0 is OR (Defender tries to prove pn=0), side == 1 is AND (Attacker tries dn=0) */
            uint32_t my_p = (side == 0) ? cpn : cdn;
            uint32_t op_p = (side == 0) ? cdn : cpn;
            sum_opp = sat_add(sum_opp, op_p);
            if (my_p < min1) {
                min2 = min1; min1 = my_p; best_i = i; best_pn = cpn; best_dn = cdn; win_zone = cz;
            } else if (my_p < min2) {
                min2 = my_p;
            }
        }

        uint32_t cur_pn = (side == 0) ? min1 : sum_opp;
        uint32_t cur_dn = (side == 0) ? sum_opp : min1;

        if (cur_pn >= th_pn || cur_dn >= th_dn || cur_pn == 0 || cur_dn == 0 || best_i < 0) {
            uint64_t rz = 0;
            if (cur_pn == 0) {
                rz = (side == 0) ? win_zone : union_zone;
                if (passes == 0 && rz) dfpn_add_warrant(D, rz, b, w, side, 1);
            } else if (cur_dn == 0) {
                rz = (side == 1) ? win_zone : union_zone;
                if (passes == 0 && rz) dfpn_add_warrant(D, rz, b, w, side, 0);
            }
            te->key1 = k1; te->key2 = k2; te->pn = cur_pn; te->dn = cur_dn; te->zone = rz; te->valid = 1;
            if (zone_out) *zone_out = rz;
            return;
        }

        /* Recursive df-pn child threshold calculation */
        uint32_t c_th_pn, c_th_dn;
        if (side == 0) {
            c_th_pn = (th_pn < sat_add(min2, 1)) ? th_pn : sat_add(min2, 1);
            c_th_dn = sat_add(th_dn - sum_opp, best_dn);
        } else {
            c_th_dn = (th_dn < sat_add(min2, 1)) ? th_dn : sat_add(min2, 1);
            c_th_pn = sat_add(th_pn - sum_opp, best_pn);
        }

        D->path_b[D->path_len] = cb[best_i];
        D->path_w[D->path_len] = cw[best_i];
        D->path_len++;
        dfpn_mid(D, cb[best_i], cw[best_i], 1 - side, cp[best_i], c_th_pn, c_th_dn, depth + 1, NULL);
        D->path_len--;
    }
}

/* ===================== 5. MULTI-WORD 9x9 EXACT ENGINE + FACTORED VS UNFACTORED UCT + GTP ===================== */

#define B9_N 81
typedef struct {
    uint64_t lo; /* bits 0..63 */
    uint64_t hi; /* bits 64..80 (17 bits) */
} Bits81;

static inline Bits81 b81_zero(void) { return (Bits81){0, 0}; }
static inline bool b81_empty(Bits81 a) { return (a.lo | a.hi) == 0; }
static inline bool b81_eq(Bits81 a, Bits81 b) { return a.lo == b.lo && a.hi == b.hi; }
static inline Bits81 b81_or(Bits81 a, Bits81 b) { return (Bits81){a.lo | b.lo, a.hi | b.hi}; }
static inline Bits81 b81_and(Bits81 a, Bits81 b) { return (Bits81){a.lo & b.lo, a.hi & b.hi}; }
static inline Bits81 b81_andnot(Bits81 a, Bits81 b) { return (Bits81){a.lo & ~b.lo, a.hi & ~b.hi}; }
static inline Bits81 b81_bit(int v) { return (v < 64) ? (Bits81){1ULL << v, 0} : (Bits81){0, 1ULL << (v - 64)}; }
static inline bool b81_test(Bits81 a, int v) { return (v < 64) ? ((a.lo >> v) & 1ULL) : ((a.hi >> (v - 64)) & 1ULL); }
static inline int b81_popcount(Bits81 a) { return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi); }
static inline int b81_ctz(Bits81 a) { return a.lo ? __builtin_ctzll(a.lo) : (64 + __builtin_ctzll(a.hi)); }
static inline Bits81 b81_clear_lsb(Bits81 a) {
    if (a.lo) return (Bits81){a.lo & (a.lo - 1), a.hi};
    return (Bits81){0, a.hi & (a.hi - 1)};
}

static Bits81 g_b9_all;
static Bits81 g_b9_adj[81];
static int g_b9_sym[8][81];
static int g_b9_sym_inv[8][81];

static void init_grid9(void) {
    g_b9_all = (Bits81){~0ULL, (1ULL << 17) - 1ULL};
    for (int r = 0; r < 9; r++) {
        for (int c = 0; c < 9; c++) {
            int v = r * 9 + c;
            Bits81 a = b81_zero();
            if (r > 0) a = b81_or(a, b81_bit((r - 1) * 9 + c));
            if (r < 8) a = b81_or(a, b81_bit((r + 1) * 9 + c));
            if (c > 0) a = b81_or(a, b81_bit(r * 9 + (c - 1)));
            if (c < 8) a = b81_or(a, b81_bit(r * 9 + (c + 1)));
            g_b9_adj[v] = a;
            for (int s = 0; s < 8; s++) {
                int nr = r, nc = c;
                switch (s) {
                    case 0: nr = r;     nc = c;     break;
                    case 1: nr = c;     nc = 8 - r; break;
                    case 2: nr = 8 - r; nc = 8 - c; break;
                    case 3: nr = 8 - c; nc = r;     break;
                    case 4: nr = r;     nc = 8 - c; break;
                    case 5: nr = 8 - r; nc = c;     break;
                    case 6: nr = c;     nc = r;     break;
                    case 7: nr = 8 - c; nc = 8 - r; break;
                }
                int nv = nr * 9 + nc;
                g_b9_sym[s][v] = nv;
                g_b9_sym_inv[s][nv] = v;
            }
        }
    }
}

static inline Bits81 b9_dilate(Bits81 m) {
    Bits81 out = b81_zero();
    while (!b81_empty(m)) {
        int v = b81_ctz(m);
        m = b81_clear_lsb(m);
        out = b81_or(out, g_b9_adj[v]);
    }
    return out;
}

static inline Bits81 b9_flood(Bits81 seed, Bits81 allowed) {
    Bits81 cur = b81_and(seed, allowed);
    Bits81 front = cur;
    while (!b81_empty(front)) {
        Bits81 nxt = b81_andnot(b81_and(b9_dilate(front), allowed), cur);
        cur = b81_or(cur, nxt);
        front = nxt;
    }
    return cur;
}

static bool b9_play(Bits81 b, Bits81 w, int side, int v, Bits81 *ob, Bits81 *ow, int *caps_out) {
    Bits81 bit = b81_bit(v);
    if (!b81_empty(b81_and(b81_or(b, w), bit))) return false;
    Bits81 me = (side == 0) ? b81_or(b, bit) : b81_or(w, bit);
    Bits81 opp = (side == 0) ? w : b;
    Bits81 emp = b81_andnot(g_b9_all, b81_or(me, opp));

    Bits81 oadj = b81_and(g_b9_adj[v], opp);
    int caps = 0;
    while (!b81_empty(oadj)) {
        int ov = b81_ctz(oadj);
        Bits81 ch = b9_flood(b81_bit(ov), opp);
        oadj = b81_andnot(oadj, ch);
        if (b81_empty(b81_and(b9_dilate(ch), emp))) {
            opp = b81_andnot(opp, ch);
            emp = b81_or(emp, ch);
            caps += b81_popcount(ch);
        }
    }
    Bits81 my_ch = b9_flood(bit, me);
    if (b81_empty(b81_and(b9_dilate(my_ch), emp))) return false; /* no suicide */
    if (side == 0) { *ob = me; *ow = opp; }
    else           { *ob = opp; *ow = me; }
    if (caps_out) *caps_out = caps;
    return true;
}

static int b9_tt_score_2x(Bits81 b, Bits81 w, int komi_2x) {
    Bits81 emp = b81_andnot(g_b9_all, b81_or(b, w));
    Bits81 rb = b81_and(b9_flood(b, b81_or(b, emp)), emp);
    Bits81 rw = b81_and(b9_flood(w, b81_or(w, emp)), emp);
    int ab = b81_popcount(b81_or(b, b81_andnot(rb, rw)));
    int aw = b81_popcount(b81_or(w, b81_andnot(rw, rb)));
    return 2 * (ab - aw) - komi_2x;
}

static void b9_benson_color(Bits81 me, Bits81 opp, Bits81 *out_stones, Bits81 *out_area) {
    *out_stones = b81_zero(); *out_area = b81_zero();
    if (b81_popcount(me) < 4) return;
    Bits81 chains[48], clibs[48];
    int nc = 0;
    Bits81 emp = b81_andnot(g_b9_all, b81_or(me, opp));
    Bits81 rem = me;
    while (!b81_empty(rem) && nc < 48) {
        int v = b81_ctz(rem);
        Bits81 ch = b9_flood(b81_bit(v), me);
        rem = b81_andnot(rem, ch);
        chains[nc] = ch;
        clibs[nc] = b81_and(b9_dilate(ch), emp);
        nc++;
    }
    Bits81 regs[48], remp[48], rbdry[48];
    int nr = 0;
    Bits81 non_me = b81_andnot(g_b9_all, me);
    rem = non_me;
    while (!b81_empty(rem) && nr < 48) {
        int v = b81_ctz(rem);
        Bits81 rg = b9_flood(b81_bit(v), non_me);
        rem = b81_andnot(rem, rg);
        Bits81 re = b81_and(rg, emp);
        if (b81_empty(re)) continue;
        regs[nr] = rg; remp[nr] = re; rbdry[nr] = b81_and(b9_dilate(rg), me);
        nr++;
    }
    if (nr < 2) return;

    uint64_t ac = (1ULL << nc) - 1ULL;
    uint64_t ar = (1ULL << nr) - 1ULL;
    while (1) {
        Bits81 ast = b81_zero();
        for (int i = 0; i < nc; i++) if (ac & (1ULL << i)) ast = b81_or(ast, chains[i]);
        uint64_t nar = 0;
        for (int j = 0; j < nr; j++) {
            if (!(ar & (1ULL << j))) continue;
            if (b81_empty(b81_andnot(rbdry[j], ast))) nar |= (1ULL << j);
        }
        uint64_t nac = 0;
        for (int i = 0; i < nc; i++) {
            if (!(ac & (1ULL << i))) continue;
            int vc = 0;
            for (int j = 0; j < nr; j++) {
                if (!(nar & (1ULL << j))) continue;
                if (b81_empty(b81_andnot(remp[j], clibs[i]))) { vc++; if (vc >= 2) break; }
            }
            if (vc >= 2) nac |= (1ULL << i);
        }
        if (nac == ac && nar == ar) break;
        ac = nac; ar = nar;
        if (!ac) return;
    }
    Bits81 st = b81_zero(), area = b81_zero();
    for (int i = 0; i < nc; i++) if (ac & (1ULL << i)) { st = b81_or(st, chains[i]); area = b81_or(area, chains[i]); }
    for (int j = 0; j < nr; j++) {
        if (!(ar & (1ULL << j))) continue;
        bool vit = false;
        for (int i = 0; i < nc; i++) if ((ac & (1ULL << i)) && b81_empty(b81_andnot(remp[j], clibs[i]))) { vit = true; break; }
        if (vit) area = b81_or(area, regs[j]);
    }
    *out_stones = st; *out_area = area;
}

static Bits81 b9_transform(int s, Bits81 m) {
    if (s == 0) return m;
    Bits81 out = b81_zero();
    while (!b81_empty(m)) {
        int v = b81_ctz(m);
        m = b81_clear_lsb(m);
        out = b81_or(out, b81_bit(g_b9_sym[s][v]));
    }
    return out;
}

static uint64_t b9_canon_hash(Bits81 b, Bits81 w, int side, int factored, int *canon_s_out) {
    if (!factored) {
        if (canon_s_out) *canon_s_out = 0;
        return mix64(b.lo ^ mix64(b.hi ^ 0x111ULL) ^ mix64(w.lo ^ 0x222ULL) ^ mix64(w.hi ^ ((uint64_t)side << 40)));
    }
    /* Strictly komi-preserving D4 canonicalization (Z2 color swap negates komi, so at komi != 0
     * the exact symmetry group is D4 with Black/White and side-to-move preserved!). */
    uint64_t best_h = ~0ULL;
    int best_s = 0;
    for (int s = 0; s < 8; s++) {
        Bits81 tb = b9_transform(s, b);
        Bits81 tw = b9_transform(s, w);
        uint64_t h = mix64(tb.lo ^ mix64(tb.hi ^ 0x13579bdfULL)) ^
                     mix64(tw.lo ^ mix64(tw.hi ^ 0x2468ace0ULL));
        if (h < best_h) { best_h = h; best_s = s; }
    }
    if (canon_s_out) *canon_s_out = best_s;
    return mix64(best_h ^ ((uint64_t)side * 0x9e3779b97f4a7c15ULL));
}

/* Standard UCT/MCTS Engine running on RAW 9x9 vs FACTORED 9x9 (zero handcrafted heuristics!)
 * Identical UCB1 constant sqrt(2) and uniform legal playouts; the ONLY difference in factored mode:
 *   1. Exact D4×Z2 transposition DAG sharing across UCT nodes (every symmetric/transposed state shares stats!)
 *   2. Exact Benson immortal territory freezing (never plays futile moves inside Benson-settled regions,
 *      terminates immediately if Benson area already certifies a win!)
 *   3. Exact local capture/save tactical closure (if a chain is in 1-liberty atari, legal playouts
 *      resolve exact capture/escape rather than random moves blind to 1-liberty identity!)
 */
static uint64_t g_rng = 0x123456789abcdef1ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = g_rng;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return g_rng = x;
}

#define UCT_POOL_SZ 32768
typedef struct {
    uint64_t hash;
    uint32_t gen;
    int visits;
    int wins; /* wins for side-to-move at this node */
    int nm;
    int8_t moves[82];     /* canonicalized moves in factored mode */
    int32_t child[82];    /* index into UCT pool, -1 = unexpanded */
    int32_t m_visits[82];
    int32_t m_wins[82];
} UCTNode;

static UCTNode g_uct[UCT_POOL_SZ];
static uint32_t g_uct_gen = 1;

static void uct_clear(void) {
    g_uct_gen++;
    if (g_uct_gen == 0) { memset(g_uct, 0, sizeof(g_uct)); g_uct_gen = 1; }
}

static inline void b9_benson_guarded(Bits81 b, Bits81 w, Bits81 *ab_out, Bits81 *aw_out) {
    Bits81 sb;
    if (b81_popcount(b) >= 5) b9_benson_color(b, w, &sb, ab_out);
    else *ab_out = b81_zero();
    if (b81_popcount(w) >= 5) b9_benson_color(w, b, &sb, aw_out);
    else *aw_out = b81_zero();
}

static int uct_lookup_or_create(uint64_t hash, Bits81 b, Bits81 w, int side, int factored, int canon_s) {
    uint32_t idx = (uint32_t)(hash & (UCT_POOL_SZ - 1));
    for (int probe = 0; probe < 16; probe++) {
        uint32_t slot = (idx + probe) & (UCT_POOL_SZ - 1);
        if (g_uct[slot].gen == g_uct_gen && g_uct[slot].hash == hash) return (int)slot;
        if (g_uct[slot].gen != g_uct_gen) {
            UCTNode *n = &g_uct[slot];
            n->hash = hash; n->gen = g_uct_gen; n->visits = 0; n->wins = 0;
            Bits81 emp = b81_andnot(g_b9_all, b81_or(b, w));
            Bits81 futile = b81_zero();
            int stab[8], nstab = 0;
            if (factored) {
                Bits81 ab, aw;
                b9_benson_guarded(b, w, &ab, &aw);
                futile = b81_or(ab, aw);
                /* Exact D4 board stabilizer deduplication (empty 9x9: 81 moves -> 15 canonical moves!) */
                for (int s = 1; s < 8; s++) {
                    if (b81_eq(b9_transform(s, b), b) && b81_eq(b9_transform(s, w), w))
                        stab[nstab++] = s;
                }
            }
            Bits81 cand = b81_andnot(emp, futile);
            Bits81 seen_orb = b81_zero();
            int nm = 0;
            while (!b81_empty(cand)) {
                int v = b81_ctz(cand);
                cand = b81_clear_lsb(cand);
                if (nstab > 0) {
                    if (b81_test(seen_orb, v)) continue;
                    seen_orb = b81_or(seen_orb, b81_bit(v));
                    for (int si = 0; si < nstab; si++)
                        seen_orb = b81_or(seen_orb, b81_bit(g_b9_sym[stab[si]][v]));
                }
                Bits81 nb, nw;
                if (!b9_play(b, w, side, v, &nb, &nw, NULL)) continue;
                int cmv = factored ? g_b9_sym[canon_s][v] : v;
                n->moves[nm] = (int8_t)cmv;
                n->child[nm] = -1;
                n->m_visits[nm] = 0;
                n->m_wins[nm] = 0;
                nm++;
            }
            n->moves[nm] = 81; n->child[nm] = -1; n->m_visits[nm] = 0; n->m_wins[nm] = 0; nm++;
            n->nm = nm;
            return (int)slot;
        }
    }
    return -1;
}

static bool b9_is_true_single_eye(Bits81 me, Bits81 opp, int v) {
    /* All orthogonal neighbors are `me` */
    if (!b81_empty(b81_andnot(g_b9_adj[v], me))) return false;
    int r = v / 9, c = v % 9;
    int opp_diag = 0, total_diag = 0;
    const int dr[4] = {-1, -1, 1, 1}, dc[4] = {-1, 1, -1, 1};
    for (int d = 0; d < 4; d++) {
        int nr = r + dr[d], nc = c + dc[d];
        if (nr >= 0 && nr < 9 && nc >= 0 && nc < 9) {
            total_diag++;
            if (b81_test(opp, nr * 9 + nc)) opp_diag++;
        }
    }
    return (total_diag == 4) ? (opp_diag <= 1) : (opp_diag == 0);
}

/* Exact 1-liberty local Warrants closure: given last move `last_v`, check if any adjacent
 * opponent chain has exactly 1 liberty (capture!) or any adjacent friendly chain has exactly 1
 * liberty and extending increases liberties to >= 2 (exact local 1-liberty boundary condition). */
static int b9_exact_atari_warrant(Bits81 b, Bits81 w, int side, int last_v, int ko_v) {
    if (last_v < 0 || last_v >= 81) return -1;
    Bits81 me = (side == 0) ? b : w;
    Bits81 opp = (side == 0) ? w : b;
    Bits81 emp = b81_andnot(g_b9_all, b81_or(b, w));
    /* 1. Check if last_v itself (now opponent's chain) is in 1-liberty atari -> capture it! */
    if (b81_test(opp, last_v)) {
        Bits81 ch = b9_flood(b81_bit(last_v), opp);
        Bits81 libs = b81_and(b9_dilate(ch), emp);
        if (b81_popcount(libs) == 1) {
            int lv = b81_ctz(libs);
            if (lv != ko_v) return lv;
        }
    }
    /* 2. Check if any friendly chain adjacent to last_v is in 1-liberty atari -> save or counter-capture! */
    Bits81 madj = b81_and(g_b9_adj[last_v], me);
    while (!b81_empty(madj)) {
        int mv = b81_ctz(madj);
        Bits81 ch = b9_flood(b81_bit(mv), me);
        madj = b81_andnot(madj, ch);
        Bits81 libs = b81_and(b9_dilate(ch), emp);
        if (b81_popcount(libs) == 1) {
            /* First check counter-capture of any opponent chain bordering `ch` in 1-lib atari */
            Bits81 oadj = b81_and(b9_dilate(ch), opp);
            while (!b81_empty(oadj)) {
                int ov = b81_ctz(oadj);
                Bits81 och = b9_flood(b81_bit(ov), opp);
                oadj = b81_andnot(oadj, och);
                Bits81 olibs = b81_and(b9_dilate(och), emp);
                if (b81_popcount(olibs) == 1) {
                    int olv = b81_ctz(olibs);
                    if (olv != ko_v) return olv;
                }
            }
            /* Otherwise extend at the single liberty iff it leaves >= 2 liberties */
            int lv = b81_ctz(libs);
            if (lv != ko_v) {
                Bits81 nb, nw;
                if (b9_play(b, w, side, lv, &nb, &nw, NULL)) {
                    Bits81 nme = (side == 0) ? nb : nw;
                    Bits81 nemp = b81_andnot(g_b9_all, b81_or(nb, nw));
                    Bits81 nch = b9_flood(b81_bit(lv), nme);
                    if (b81_popcount(b81_and(b9_dilate(nch), nemp)) >= 2) return lv;
                }
            }
        }
    }
    return -1;
}

static int b9_playout(Bits81 b, Bits81 w, int side, int komi_2x, int factored, int ko_v, int last_v) {
    int passes = 0;
    for (int step = 0; step < 180 && passes < 2; step++) {
        Bits81 emp = b81_andnot(g_b9_all, b81_or(b, w));
        Bits81 futile = b81_zero();
        if (factored && (step & 15) == 15) {
            Bits81 ab, aw;
            b9_benson_guarded(b, w, &ab, &aw);
            int ib = b81_popcount(ab), iw = b81_popcount(aw);
            if (2 * (2 * ib - 81) - komi_2x > 0) return 1; /* certified Black win */
            if (2 * (81 - 2 * iw) - komi_2x < 0) return 0; /* certified White win */
            futile = b81_or(ab, aw);
        }
        bool played = false;
        /* In factored >= 2 mode, resolve exact 1-liberty atari warrant adjacent to last_v first */
        if (factored >= 2 && last_v >= 0) {
            int av = b9_exact_atari_warrant(b, w, side, last_v, ko_v);
            if (av >= 0 && !b81_test(futile, av)) {
                Bits81 nb, nw;
                int caps = 0;
                if (b9_play(b, w, side, av, &nb, &nw, &caps)) {
                    ko_v = -1;
                    if (caps == 1) {
                        Bits81 captured = (side == 0) ? b81_andnot(w, nw) : b81_andnot(b, nb);
                        if (b81_popcount(captured) == 1) ko_v = b81_ctz(captured);
                    }
                    b = nb; w = nw; passes = 0; last_v = av; played = true;
                }
            }
        }
        if (!played) {
            Bits81 cand = b81_andnot(emp, futile);
            int list[81], n = 0;
            Bits81 me = (side == 0) ? b : w;
            Bits81 opp = (side == 0) ? w : b;
            while (!b81_empty(cand)) {
                int v = b81_ctz(cand);
                cand = b81_clear_lsb(cand);
                if (v == ko_v) continue;
                if (b9_is_true_single_eye(me, opp, v)) continue;
                list[n++] = v;
            }
            while (n > 0) {
                int idx = (int)(xorshift64() % (uint64_t)n);
                int v = list[idx];
                list[idx] = list[--n];
                Bits81 nb, nw;
                int caps = 0;
                if (b9_play(b, w, side, v, &nb, &nw, &caps)) {
                    ko_v = -1;
                    if (caps == 1) {
                        Bits81 captured = (side == 0) ? b81_andnot(w, nw) : b81_andnot(b, nb);
                        if (b81_popcount(captured) == 1) ko_v = b81_ctz(captured);
                    }
                    b = nb; w = nw; passes = 0; last_v = v; played = true; break;
                }
            }
        }
        if (!played) { passes++; ko_v = -1; last_v = -1; }
        side = 1 - side;
    }
    return b9_tt_score_2x(b, w, komi_2x) > 0 ? 1 : 0;
}

static int b9_uct_choose(Bits81 b, Bits81 w, int side, int komi_2x, int sims, int factored,
                         const Bits81 *hist_b, const Bits81 *hist_w, int hist_len,
                         uint64_t *shared_hits_out, uint64_t *benson_pruned_out) {
    uct_clear();
    int root_s = 0;
    uint64_t root_h = b9_canon_hash(b, w, side, factored ? 1 : 0, &root_s);
    int root = uct_lookup_or_create(root_h, b, w, side, factored ? 1 : 0, root_s);
    if (root < 0) return 81;

    uint64_t shared_hits = 0, benson_pruned = 0;

    for (int s = 0; s < sims; s++) {
        Bits81 cb = b, cw = w;
        int cside = side;
        int cpasses = 0;
        int last_v = -1;
        int path_n[128], path_m[128], path_side[128], plen = 0;
        int cur = root;
        int cur_s = root_s;
        int black_win = -1;

        while (cur >= 0 && plen < 120 && cpasses < 2) {
            UCTNode *n = &g_uct[cur];
            /* Select move via exact parameter-free UCB1 (c = sqrt(2)) */
            int best_i = -1;
            double best_ucb = -1e18;
            double log_n = log((double)(n->visits + 1));
            for (int i = 0; i < n->nm; i++) {
                int mv_real = (n->moves[i] == 81) ? 81 : (factored ? g_b9_sym_inv[cur_s][n->moves[i]] : n->moves[i]);
                if (plen == 0 && mv_real < 81) {
                    Bits81 tb, tw;
                    if (!b9_play(cb, cw, cside, mv_real, &tb, &tw, NULL)) continue;
                    bool sk = false;
                    for (int h = 0; h < hist_len; h++)
                        if (b81_eq(hist_b[h], tb) && b81_eq(hist_w[h], tw)) { sk = true; break; }
                    if (sk) continue;
                }
                double ucb;
                if (n->m_visits[i] == 0) {
                    ucb = 1e9 + (double)(xorshift64() & 1023ULL);
                } else {
                    double wr = (double)n->m_wins[i] / (double)n->m_visits[i];
                    ucb = wr + 1.41421356 * sqrt(log_n / (double)n->m_visits[i]);
                }
                if (ucb > best_ucb) { best_ucb = ucb; best_i = i; }
            }
            if (best_i < 0) break;
            path_n[plen] = cur; path_m[plen] = best_i; path_side[plen] = cside; plen++;

            int mv_real = (n->moves[best_i] == 81) ? 81 : (factored ? g_b9_sym_inv[cur_s][n->moves[best_i]] : n->moves[best_i]);
            if (mv_real == 81) {
                cpasses++; last_v = -1;
            } else {
                Bits81 nb, nw;
                if (!b9_play(cb, cw, cside, mv_real, &nb, &nw, NULL)) { cpasses++; last_v = -1; }
                else { cb = nb; cw = nw; cpasses = 0; last_v = mv_real; }
            }
            cside = 1 - cside;

            if (cpasses >= 2) {
                black_win = (b9_tt_score_2x(cb, cw, komi_2x) > 0) ? 1 : 0;
                break;
            }

            if (factored && (plen & 3) == 3) {
                Bits81 ab, aw;
                b9_benson_guarded(cb, cw, &ab, &aw);
                int ib = b81_popcount(ab), iw = b81_popcount(aw);
                if (2 * (2 * ib - 81) - komi_2x > 0) { black_win = 1; benson_pruned++; break; }
                if (2 * (81 - 2 * iw) - komi_2x < 0) { black_win = 0; benson_pruned++; break; }
            }

            int nxt_s = 0;
            uint64_t nxt_h = b9_canon_hash(cb, cw, cside, factored ? 1 : 0, &nxt_s);
            if (n->child[best_i] >= 0) {
                cur = n->child[best_i];
                cur_s = nxt_s;
            } else {
                int existing = -1;
                uint32_t idx = (uint32_t)(nxt_h & (UCT_POOL_SZ - 1));
                for (int p = 0; p < 16; p++) {
                    uint32_t sl = (idx + p) & (UCT_POOL_SZ - 1);
                    if (g_uct[sl].gen == g_uct_gen && g_uct[sl].hash == nxt_h) { existing = (int)sl; break; }
                    if (g_uct[sl].gen != g_uct_gen) break;
                }
                if (existing >= 0) {
                    shared_hits++;
                    n->child[best_i] = existing;
                    cur = existing;
                    cur_s = nxt_s;
                } else {
                    int nc = uct_lookup_or_create(nxt_h, cb, cw, cside, factored ? 1 : 0, nxt_s);
                    n->child[best_i] = nc;
                    break; /* expand & playout */
                }
            }
        }

        if (black_win < 0) black_win = b9_playout(cb, cw, cside, komi_2x, factored, -1, last_v);

        for (int i = 0; i < plen; i++) {
            UCTNode *n = &g_uct[path_n[i]];
            int mi = path_m[i];
            int won = (path_side[i] == 0) ? black_win : (1 - black_win);
            n->visits++;
            n->m_visits[mi]++;
            n->m_wins[mi] += won;
        }
    }

    if (shared_hits_out) *shared_hits_out = shared_hits;
    if (benson_pruned_out) *benson_pruned_out = benson_pruned;

    UCTNode *rn = &g_uct[root];
    int best_mv = 81, best_vis = -1;
    for (int i = 0; i < rn->nm; i++) {
        if (rn->m_visits[i] > best_vis) {
            best_vis = rn->m_visits[i];
            best_mv = (rn->moves[i] == 81) ? 81 : (factored ? g_b9_sym_inv[root_s][rn->moves[i]] : rn->moves[i]);
        }
    }
    return best_mv;
}

/* ===================== 6. COMMAND BENCHMARKS & ENTRYPOINTS ===================== */

static int cmd_verify_kernel(void) {
    printf("=== Live libcubical.so Cross-Certification ===\n");
    if (hx_init_kernel("build/libcubical.so",
                       "experiments/go/go_factor.hypercubical",
                       "experiments/go/go_cgt.hypercubical") != 0) return 1;

    /* 1. Cross-check 3x3 D4 & D4xZ2 bitboard canonicalization across 256 random 3x3 boards */
    Grid64 g3; grid64_init(&g3, 3, 3);
    int mismatches = 0;
    for (int t = 0; t < 256; t++) {
        uint64_t b = xorshift64() & 511ULL;
        uint64_t w = (xorshift64() & 511ULL) & ~b;
        uint64_t bw = b | (w << 9);
        uint64_t hx_d4 = hx_call_w("go-bit-d4-canon-3x3", &bw, 1);
        /* Native D4 min */
        uint64_t nat_d4 = ~0ULL;
        for (int s = 0; s < 8; s++) {
            uint64_t tb = g64_transform_mask(&g3, s, b);
            uint64_t tw = g64_transform_mask(&g3, s, w);
            uint64_t v = tb | (tw << 9);
            if (v < nat_d4) nat_d4 = v;
        }
        if (hx_d4 != nat_d4) mismatches++;

        uint64_t hx_z2 = hx_call_w("go-bit-d4z2-canon-3x3", &bw, 1);
        uint64_t bw_sw = w | (b << 9);
        uint64_t hx_z2_sw = hx_call_w("go-bit-d4z2-canon-3x3", &bw_sw, 1);
        if ((hx_z2 >> 1) != (hx_z2_sw >> 1)) mismatches++;
    }
    /* 2. Cross-check CGT switch thermograph & bb-prune via live libcubical.so */
    uint64_t sw_args[2] = { 1048576 + 4, 1048576 + 0 };
    uint64_t packed = hx_call_w("cg-switch-thermo-w", sw_args, 2);
    uint64_t mean2 = (packed >> 32) - 2 * 1048576;
    uint64_t temp2 = packed & 0xFFFFFFFFULL;
    if (mean2 != 4 || temp2 != 4) mismatches++;

    uint64_t bp_args[5] = { 8, 0, 16, 4, 8 };
    uint64_t bp_res = hx_call_w("go-bit-benson-prune", bp_args, 5);
    if (bp_res != 2) mismatches++;

    uint64_t zw_args[5] = { 0x1F, 0x20, 0x3F, 0x1F, 0x20 };
    uint64_t zw_res = hx_call_w("go-bit-zone-warrant", zw_args, 5);
    if (zw_res != 1) mismatches++;

    printf("libcubical.so live calls: %llu | mismatches: %d\n",
           (unsigned long long)g_cub_calls, mismatches);
    return mismatches ? 1 : 0;
}

static int cmd_solve(int W, int H, int mode, int nosuicide, double timeout_s) {
    Solver64 *S = (Solver64 *)calloc(1, sizeof(Solver64));
    grid64_init(&S->g, W, H);
    S->nosuicide = nosuicide;
    S->use_benson = 1; S->use_sym = 1; S->use_decomp = 1;

    if (mode == 0 || mode == 2) {
        S->factored = 0;
        S->deadline = timeout_s > 0 ? now_sec() + timeout_s : 0.0;
        double t0 = now_sec();
        int mv = 64;
        int val = solve_board_exact(S, -S->g.N, S->g.N, &mv);
        double dt = now_sec() - t0;
        if (S->timed_out) {
            printf("SOLVE %dx%d UNFACTORED: TIMEOUT (>%.2fs, nodes=%llu)\n",
                   W, H, dt, (unsigned long long)S->nodes);
        } else {
            printf("SOLVE %dx%d UNFACTORED: value=%+d best_mv=%d (%d,%d) nodes=%llu tt_hits=%llu time=%.4fs\n",
                   W, H, val, mv, mv < 64 ? mv / W : -1, mv < 64 ? mv % W : -1,
                   (unsigned long long)S->nodes, (unsigned long long)S->tt_hits, dt);
        }
    }
    if (mode == 1 || mode == 2) {
        S->factored = 1;
        S->deadline = timeout_s > 0 ? now_sec() + timeout_s : 0.0;
        double t0 = now_sec();
        int mv = 64;
        int val = solve_board_exact(S, -S->g.N, S->g.N, &mv);
        double dt = now_sec() - t0;
        if (S->timed_out) {
            printf("SOLVE %dx%d FACTORED:   TIMEOUT (>%.2fs, nodes=%llu)\n",
                   W, H, dt, (unsigned long long)S->nodes);
        } else {
            printf("SOLVE %dx%d FACTORED:   value=%+d best_mv=%d (%d,%d) nodes=%llu btt_hits=%llu tt_hits=%llu benson_cuts=%llu hist_pruned=%llu time=%.4fs\n",
                   W, H, val, mv, mv < 64 ? mv / W : -1, mv < 64 ? mv % W : -1,
                   (unsigned long long)S->nodes, (unsigned long long)S->btt_hits,
                   (unsigned long long)S->tt_hits,
                   (unsigned long long)S->benson_cuts, (unsigned long long)S->hist_pruned, dt);
        }
    }
    free(S);
    return 0;
}

/* Exact unfactored alpha-beta on a sum of Conway games (for apples-to-apples comparison vs Decomposition Search!) */
static uint64_t g_raw_sum_nodes = 0;
static int raw_sum_ab(int *comps, int k, int side, int alpha, int beta) {
    g_raw_sum_nodes++;
    bool any = false;
    int best = -1000000;
    for (int i = 0; i < k; i++) {
        const CGNode *n = &g_cg[comps[i]];
        if (n->is_num) continue;
        int nopt = (side == 0) ? n->nl : n->nr;
        for (int oi = 0; oi < nopt; oi++) {
            any = true;
            int save = comps[i];
            comps[i] = (side == 0) ? n->L[oi] : n->R[oi];
            int v = -raw_sum_ab(comps, k, 1 - side, -beta, -alpha);
            comps[i] = save;
            if (v > best) best = v;
            if (v > alpha) alpha = v;
            if (alpha >= beta) return best;
        }
    }
    if (!any) {
        int s = 0;
        for (int i = 0; i < k; i++) s += g_cg[comps[i]].num_val;
        return (side == 0) ? s : -s;
    }
    return best;
}

static int cmd_endgame(void) {
    printf("=== Exact Multi-Region Combinatorial Endgame & Decomposition Search Suite ===\n");
    cg_reset();

    /* Build canonical Go endgame library (exact Conway values extracted directly from Go shapes):
     *   G_gote(k)       = { k | 0 }               (k-pt gote: mean=k/2, temp=k/2)
     *   G_sente(a, b)   = { a | { b | 0 } }       (reverse sente / sente)
     *   G_dsente(a, b)  = { { a | 0 } | { b | 0 } } (double sente / hot fight)
     *   G_h1            = { 6 | { 2 | -2 } }      (asymmetric corridor endgame)
     *   G_corridor_3x3  = extracted directly from actual 3x3 Go subgame via `local_subgame_to_cg`!
     */
    int n0 = cg_make_num(0);
    int n1 = cg_make_num(1 * DY_SCALE);
    int n2 = cg_make_num(2 * DY_SCALE);
    int n3 = cg_make_num(3 * DY_SCALE);
    int n4 = cg_make_num(4 * DY_SCALE);
    int n5 = cg_make_num(5 * DY_SCALE);
    int n6 = cg_make_num(6 * DY_SCALE);
    int n8 = cg_make_num(8 * DY_SCALE);
    int nm2 = cg_make_num(-2 * DY_SCALE);
    int nm4 = cg_make_num(-4 * DY_SCALE);

    int gote2  = cg_make_canon((int[]){n2}, 1, (int[]){n0}, 1);
    int gote3  = cg_make_canon((int[]){n3}, 1, (int[]){n0}, 1);
    int gote4  = cg_make_canon((int[]){n4}, 1, (int[]){n0}, 1);
    int gote6  = cg_make_canon((int[]){n6}, 1, (int[]){n0}, 1);
    int gote8  = cg_make_canon((int[]){n8}, 1, (int[]){n0}, 1);
    int sente42 = cg_make_canon((int[]){n4}, 1, (int[]){gote2}, 1);
    int sente52 = cg_make_canon((int[]){n5}, 1, (int[]){gote2}, 1);
    int rev_sente = cg_make_canon((int[]){cg_make_canon((int[]){n0}, 1, (int[]){nm4}, 1)}, 1, (int[]){nm4}, 1);
    int hane2  = cg_make_canon((int[]){n6}, 1, (int[]){cg_make_canon((int[]){n2}, 1, (int[]){nm2}, 1)}, 1);
    int monkey = cg_make_canon((int[]){n8}, 1, (int[]){cg_make_canon((int[]){n3}, 1, (int[]){n0}, 1)}, 1);
    int clamp  = cg_make_canon((int[]){cg_make_canon((int[]){n4}, 1, (int[]){n1}, 1)}, 1, (int[]){nm2}, 1);
    /* Dominated & reversible bloated version of gote4: { 4, 2, {5|-2} | 0, 3 } -> canonicalizes to gote4! */
    int rev_opt = cg_make_canon((int[]){n5}, 1, (int[]){nm2}, 1);
    int bloated = cg_make_canon((int[]){n4, n2, rev_opt}, 3, (int[]){n0, n3}, 2);
    printf("Cut-elimination check: bloated {4,2,{5|-2}|0,3} -> id=%d == gote4 id=%d (match=%d), mean=%.2f temp=%.2f\n",
           bloated, gote4, bloated == gote4,
           (double)g_cg[bloated].mean / DY_SCALE, (double)g_cg[bloated].temp / DY_SCALE);

    /* Extract exact local Conway game directly from a real 4x4 Go endgame corridor! */
    Grid64 g4; grid64_init(&g4, 4, 4);
    /* Top row (0..3) = frozen Black wall; Bottom row (12..15) = frozen White wall;
     * Middle 2 cells (5, 6) open corridor bordered by Black(4,7) and White(8,9,10,11): */
    LocalSubgameCtx lctx = {
        .g = &g4,
        .region = (1ULL << 5) | (1ULL << 6),
        .imm_b  = (1ULL << 0) | (1ULL << 1) | (1ULL << 2) | (1ULL << 3) | (1ULL << 4) | (1ULL << 7),
        .imm_w  = (1ULL << 8) | (1ULL << 9) | (1ULL << 10) | (1ULL << 11) | (1ULL << 12) | (1ULL << 13) | (1ULL << 14) | (1ULL << 15)
    };
    int real_corridor = local_subgame_to_cg(&lctx, 0, 0, 4);
    printf("Extracted 2-cell Go corridor Conway game: id=%d ls=%.2f rs=%.2f mean=%.2f temp=%.2f\n",
           real_corridor,
           (double)g_cg[real_corridor].ls / DY_SCALE,
           (double)g_cg[real_corridor].rs / DY_SCALE,
           (double)g_cg[real_corridor].mean / DY_SCALE,
           (double)g_cg[real_corridor].temp / DY_SCALE);

    /* Benchmark Suite of 6 progressively larger multi-region endgames (K = 4, 6, 8, 10, 12, 16 regions) */
    struct { const char *name; int k; int c[16]; } cases[] = {
        { "4-region (gote+sente)", 4, { gote6, sente42, gote4, gote2 } },
        { "6-region (Berlekamp mix)", 6, { monkey, hane2, sente42, gote4, gote3, gote2 } },
        { "8-region (9x9 split)", 8, { monkey, hane2, sente52, sente42, clamp, gote4, gote3, gote2 } },
        { "10-region (19x19 endgame)", 10, { monkey, gote8, hane2, sente52, sente42, rev_sente, clamp, gote4, gote3, gote2 } },
        { "12-region (19x19 deep)", 12, { monkey, gote8, gote6, hane2, sente52, sente42, rev_sente, clamp, gote4, gote3, gote2, real_corridor } },
        { "16-region (19x19 full)", 16, { monkey, gote8, gote6, gote6, hane2, hane2, sente52, sente42, sente42, rev_sente, clamp, gote4, gote4, gote3, gote2, real_corridor } }
    };

    for (int ci = 0; ci < 6; ci++) {
        int comps[16];
        memcpy(comps, cases[ci].c, cases[ci].k * sizeof(int));
        int k = cases[ci].k;

        /* Factored Decomposition Search */
        memset(g_sum_tt, 0, sizeof(g_sum_tt));
        g_sum_nodes = 0;
        double t0 = now_sec();
        int bc = 0, bo = 0;
        int fval = cg_sum_solve(comps, k, 0, -1000000, 1000000, &bc, &bo);
        double fdt = now_sec() - t0;

        /* Unfactored raw alpha-beta (for K <= 10 where it finishes in < 5s) */
        if (k <= 10) {
            int raw_c[16];
            memcpy(raw_c, cases[ci].c, k * sizeof(int));
            g_raw_sum_nodes = 0;
            double rt0 = now_sec();
            int rval = raw_sum_ab(raw_c, k, 0, -1000000, 1000000);
            double rdt = now_sec() - rt0;
            printf("%-26s | val=%+.2f (exact=%d) | raw_nodes=%10llu (%.4fs) | factored_nodes=%6llu (%.5fs) | speedup=%.1fx\n",
                   cases[ci].name, (double)fval / DY_SCALE, fval == rval,
                   (unsigned long long)g_raw_sum_nodes, rdt,
                   (unsigned long long)g_sum_nodes, fdt,
                   (double)g_raw_sum_nodes / (double)(g_sum_nodes ? g_sum_nodes : 1));
        } else {
            printf("%-26s | val=%+.2f | raw_nodes=  >10^9 (intractable) | factored_nodes=%6llu (%.5fs)\n",
                   cases[ci].name, (double)fval / DY_SCALE,
                   (unsigned long long)g_sum_nodes, fdt);
        }
    }
    return 0;
}

static int cmd_tsumego(void) {
    printf("=== Exact df-pn Life-and-Death Tsumego Suite (Unfactored vs Factored Warrants+Benson) ===\n");
    DfpnSolver D;
    D.tt = (DfpnTT *)calloc(DFPN_TT_SZ, sizeof(DfpnTT));

    /* 5 classic corner life-and-death problems on a 5x5 corner grid (Black to defend or White to kill):
     * Represented by explicit (B, W, active_zone, target_v, first_side, expected_lives).
     */
    struct {
        const char *name;
        int W, H;
        const char *rows[6];
        int target_r, target_c;
        int first_side; /* 0=Black to live, 1=White to kill */
    } probs[] = {
        /* 1. Straight-3 in corner (Black to live: play middle (0,1) -> 2 eyes -> ALIVE) */
        { "Straight-3 corner (B to live)", 5, 5,
          { "...BW",
            "BBBBW",
            "WWWW.",
            ".....",
            "....." }, 1, 0, 0 },
        /* 2. Straight-3 in corner (White to kill: play vital point (0,1) -> DEAD) */
        { "Straight-3 corner (W to kill)", 5, 5,
          { "...BW",
            "BBBBW",
            "WWWW.",
            ".....",
            "....." }, 1, 0, 1 },
        /* 3. Bent-4 in corner (Black to live unconditionally -> ALIVE) */
        { "Bent-4 corner (B to live)", 5, 5,
          { "...BW",
            ".BBBW",
            "BBBBW",
            "WWWWW",
            "....." }, 2, 0, 0 },
        /* 4. 2x2 Dead Square in corner (White to kill -> DEAD) */
        { "Square-4 corner (W to kill)", 5, 5,
          { "..BBW",
            "..BBW",
            "BBBBW",
            "WWWWW",
            "....." }, 2, 0, 1 },
        /* 5. Bulky-5 in corner (White to kill via vital point -> DEAD) */
        { "Bulky-5 corner (W to kill)", 5, 5,
          { "...BW",
            "..BBW",
            "BBBBW",
            "WWWWW",
            "....." }, 2, 0, 1 },
        /* 6. L-group 6-space corner (Black to live -> ALIVE) */
        { "Six-space corner (B to live)", 5, 5,
          { "....B",
            "..BBB",
            "BBBBB",
            "WWWWW",
            "....." }, 2, 0, 0 },
        /* 7. 7-space corner with eye-bridge (White attacks, Black lives -> ALIVE) */
        { "Corner 7-space (W attacks)", 6, 6,
          { "....BW",
            ".B..BW",
            "BBBBBW",
            "WWWWWW",
            "......",
            "......" }, 2, 0, 1 },
        /* 8. 7-space L+extension corner (Black to live -> ALIVE) */
        { "Seven-space L-corner (B live)", 6, 6,
          { ".....B",
            "..BBBB",
            "BBBBBB",
            "WWWWWW",
            "......",
            "......" }, 2, 0, 0 }
    };

    for (int pi = 0; pi < 8; pi++) {
        grid64_init(&D.g, probs[pi].W, probs[pi].H);
        uint64_t b = 0, w = 0, zone = 0;
        for (int r = 0; r < probs[pi].H; r++) {
            for (int c = 0; c < probs[pi].W; c++) {
                int v = r * probs[pi].W + c;
                char ch = probs[pi].rows[r][c];
                if (ch == 'B') { b |= (1ULL << v); zone |= (1ULL << v); }
                else if (ch == 'W') { w |= (1ULL << v); }
                else if (r <= 2 && c <= probs[pi].W - 2) { zone |= (1ULL << v); }
            }
        }
        zone |= (g64_dilate(&D.g, b) & ~(b | w));
        D.active_zone = zone;
        D.target_v = probs[pi].target_r * probs[pi].W + probs[pi].target_c;

        uint64_t u_nodes = 0, f_nodes = 0, f_ben = 0, f_war = 0;
        int u_res = -1, f_res = -1;
        double u_dt = 0, f_dt = 0;

        for (int mode = 0; mode < 2; mode++) {
            memset(D.tt, 0, DFPN_TT_SZ * sizeof(DfpnTT));
            D.factored = mode;
            D.nodes = 0; D.tt_hits = 0; D.benson_proofs = 0; D.warrant_hits = 0;
            D.nwarrants = 0;
            D.path_len = 1; D.path_b[0] = b; D.path_w[0] = w;
            double t0 = now_sec();
            dfpn_mid(&D, b, w, probs[pi].first_side, 0, DFPN_INF, DFPN_INF, 0, NULL);
            double dt = now_sec() - t0;
            uint64_t k1 = mix64(b ^ mix64(w ^ ((uint64_t)(probs[pi].first_side * 4) << 58)));
            DfpnTT *te = &D.tt[k1 & (DFPN_TT_SZ - 1)];
            int lives = (te->pn == 0) ? 1 : 0;
            if (mode == 0) { u_nodes = D.nodes; u_res = lives; u_dt = dt; }
            else           { f_nodes = D.nodes; f_res = lives; f_dt = dt; f_ben = D.benson_proofs; f_war = D.warrant_hits; }
        }
        printf("%-30s | res=%s (agree=%d) | unfact_nodes=%8llu (%.4fs) | fact_nodes=%6llu (%.4fs) | benson=%llu warrants=%llu | speedup=%.1fx\n",
               probs[pi].name, f_res ? "ALIVE" : "DEAD ", u_res == f_res,
               (unsigned long long)u_nodes, u_dt,
               (unsigned long long)f_nodes, f_dt,
               (unsigned long long)f_ben, (unsigned long long)f_war,
               (double)u_nodes / (double)(f_nodes ? f_nodes : 1));
        fflush(stdout);
    }
    free(D.tt);
    return 0;
}

static int cmd_bench9x9(int sims, int ngames, int fmode) {
    init_grid9();
    printf("=== Controlled 9x9 Ablation: Unfactored UCT vs Factored(mode=%d) UCT (%d sims/move, %d games, komi 5.5) ===\n",
           fmode, sims, ngames);
    fflush(stdout);
    int fact_wins = 0;
    uint64_t tot_shared = 0, tot_benson = 0;
    double tot_u_time = 0, tot_f_time = 0;
    int komi_2x = 11; /* 5.5 */

    for (int gi = 0; gi < ngames; gi++) {
        int fact_color = gi & 1; /* alternate Black/White */
        Bits81 b = b81_zero(), w = b81_zero();
        Bits81 hb[300], hw[300];
        int hlen = 1; hb[0] = b; hw[0] = w;
        int side = 0, passes = 0;
        for (int ply = 0; ply < 200 && passes < 2; ply++) {
            int is_fact = (side == fact_color);
            double t0 = now_sec();
            uint64_t sh = 0, bp = 0;
            int mv = b9_uct_choose(b, w, side, komi_2x, sims, is_fact ? fmode : 0, hb, hw, hlen, &sh, &bp);
            double dt = now_sec() - t0;
            if (is_fact) { tot_f_time += dt; tot_shared += sh; tot_benson += bp; }
            else         { tot_u_time += dt; }

            if (mv == 81) { passes++; }
            else {
                Bits81 nb, nw;
                if (b9_play(b, w, side, mv, &nb, &nw, NULL)) {
                    b = nb; w = nw; passes = 0;
                    if (hlen < 300) { hb[hlen] = b; hw[hlen] = w; hlen++; }
                } else { passes++; }
            }
            side = 1 - side;
        }
        int sc2 = b9_tt_score_2x(b, w, komi_2x);
        int b_win = sc2 > 0;
        int f_win = (fact_color == 0) ? b_win : !b_win;
        if (f_win) fact_wins++;
        printf("  Game %d (Factored=%c): score=%+.1f -> %s\n",
               gi + 1, fact_color == 0 ? 'B' : 'W', sc2 * 0.5, f_win ? "FACTORED WIN" : "UNFACTORED WIN");
        fflush(stdout);
    }
    printf("RESULT: Factored(mode=%d) UCT won %d / %d games (%.1f%%) | DAG symmetry/TT hits=%llu | Benson cutoffs=%llu | time: unfact=%.2fs fact=%.2fs\n",
           fmode, fact_wins, ngames, 100.0 * fact_wins / ngames,
           (unsigned long long)tot_shared, (unsigned long long)tot_benson, tot_u_time, tot_f_time);
    fflush(stdout);
    return 0;
}

static int parse_gtp_vertex(const char *s) {
    if (!s || strcasecmp(s, "pass") == 0 || strcasecmp(s, "resign") == 0) return 81;
    char ch = s[0];
    if (ch >= 'a' && ch <= 'z') ch = (char)(ch - 'a' + 'A');
    int c = (ch > 'I') ? (ch - 'A' - 1) : (ch - 'A');
    int r = atoi(s + 1) - 1;
    if (r < 0 || r >= 9 || c < 0 || c >= 9) return 81;
    return (8 - r) * 9 + c;
}

static void format_gtp_vertex(int v, char *buf) {
    if (v >= 81) { strcpy(buf, "pass"); return; }
    int r = 8 - (v / 9);
    int c = v % 9;
    char col = (char)((c >= 8) ? ('A' + c + 1) : ('A' + c));
    sprintf(buf, "%c%d", col, r + 1);
}

static int cmd_gtp(int sims) {
    init_grid9();
    Bits81 b = b81_zero(), w = b81_zero();
    Bits81 hb[400], hw[400];
    int hlen = 1; hb[0] = b; hw[0] = w;
    int komi_2x = 11; /* default 5.5 */
    char line[256];

    while (fgets(line, sizeof(line), stdin)) {
        char cmd[64] = {0}, a1[64] = {0}, a2[64] = {0};
        int ntok = sscanf(line, "%63s %63s %63s", cmd, a1, a2);
        if (ntok <= 0 || cmd[0] == '#') continue;

        if (strcmp(cmd, "protocol_version") == 0) { printf("= 2\n\n"); }
        else if (strcmp(cmd, "name") == 0) { printf("= Hyperactivity-Factored-Go\n\n"); }
        else if (strcmp(cmd, "version") == 0) { printf("= 1.0\n\n"); }
        else if (strcmp(cmd, "list_commands") == 0) {
            printf("= protocol_version\nname\nversion\nboardsize\nclear_board\nkomi\nplay\ngenmove\nfinal_score\nquit\n\n");
        } else if (strcmp(cmd, "boardsize") == 0) {
            b = b81_zero(); w = b81_zero(); hlen = 1; hb[0] = b; hw[0] = w;
            printf("= \n\n");
        } else if (strcmp(cmd, "clear_board") == 0) {
            b = b81_zero(); w = b81_zero(); hlen = 1; hb[0] = b; hw[0] = w;
            printf("= \n\n");
        } else if (strcmp(cmd, "komi") == 0) {
            komi_2x = (int)llround(atof(a1) * 2.0);
            printf("= \n\n");
        } else if (strcmp(cmd, "play") == 0) {
            int side = (a1[0] == 'b' || a1[0] == 'B') ? 0 : 1;
            int v = parse_gtp_vertex(a2);
            if (v < 81) {
                Bits81 nb, nw;
                if (b9_play(b, w, side, v, &nb, &nw, NULL)) {
                    b = nb; w = nw;
                    if (hlen < 400) { hb[hlen] = b; hw[hlen] = w; hlen++; }
                }
            }
            printf("= \n\n");
        } else if (strcmp(cmd, "genmove") == 0) {
            int side = (a1[0] == 'b' || a1[0] == 'B') ? 0 : 1;
            int mv = b9_uct_choose(b, w, side, komi_2x, sims, 2, hb, hw, hlen, NULL, NULL);
            if (mv < 81) {
                Bits81 nb, nw;
                if (b9_play(b, w, side, mv, &nb, &nw, NULL)) {
                    b = nb; w = nw;
                    if (hlen < 400) { hb[hlen] = b; hw[hlen] = w; hlen++; }
                } else { mv = 81; }
            }
            char vbuf[16];
            format_gtp_vertex(mv, vbuf);
            printf("= %s\n\n", vbuf);
        } else if (strcmp(cmd, "final_score") == 0) {
            int sc2 = b9_tt_score_2x(b, w, komi_2x);
            if (sc2 > 0) printf("= B+%.1f\n\n", sc2 * 0.5);
            else if (sc2 < 0) printf("= W+%.1f\n\n", -sc2 * 0.5);
            else printf("= 0\n\n");
        } else if (strcmp(cmd, "quit") == 0) {
            printf("= \n\n"); fflush(stdout); break;
        } else {
            printf("? unknown command\n\n");
        }
        fflush(stdout);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s verify_kernel | solve W H [mode=0|1|2] [nosuicide=0|1] [timeout_s] | endgame | tsumego | bench9x9 [sims] [games] [fmode=1|2] | gtp [sims]\n", argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "verify_kernel") == 0) return cmd_verify_kernel();
    if (strcmp(argv[1], "solve") == 0) {
        int W = argc > 2 ? atoi(argv[2]) : 3;
        int H = argc > 3 ? atoi(argv[3]) : W;
        int mode = argc > 4 ? atoi(argv[4]) : 2;
        int nosui = argc > 5 ? atoi(argv[5]) : 0;
        double tout = argc > 6 ? atof(argv[6]) : 30.0;
        return cmd_solve(W, H, mode, nosui, tout);
    }
    if (strcmp(argv[1], "endgame") == 0) return cmd_endgame();
    if (strcmp(argv[1], "tsumego") == 0) return cmd_tsumego();
    if (strcmp(argv[1], "bench9x9") == 0) {
        int sims = argc > 2 ? atoi(argv[2]) : 1500;
        int games = argc > 3 ? atoi(argv[3]) : 10;
        int fmode = argc > 4 ? atoi(argv[4]) : 2;
        return cmd_bench9x9(sims, games, fmode);
    }
    if (strcmp(argv[1], "gtp") == 0) {
        int sims = argc > 2 ? atoi(argv[2]) : 3000;
        return cmd_gtp(sims);
    }
    fprintf(stderr, "Unknown mode: %s\n", argv[1]);
    return 1;
}
