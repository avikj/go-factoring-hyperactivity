#!/usr/bin/env python3
"""
bench_factored_katago.py — Rigorous Apples-to-Apples Benchmarks:
Real Factored KataGo (C++ exact D4 + Benson + Boundary-Typed Endgame Decomposition)
vs. Real Stock KataGo 1.15.3 (untouched binary, identical model/backend/flags).

Benchmarks:
  C. 9x9 Benson-Walled 4-Quadrant Split Endgame Exactness (ms vs 18s)
  B. Symmetric & Midgame/Endgame Position Speedup Suite (200, 500, 1000 visits)
  A. Head-to-Head 9x9 GTP Match (20 alternating games, equal wall-clock time/move)

Saves complete verified outputs to:
  /home/antigravity/avikj/hyperactivity/experiments/go/results_factored_katago.json
"""

import json
import os
import re
import subprocess
import sys
import threading
import time

ROOT = "/home/antigravity/avikj/hyperactivity"
OUT_JSON = os.path.join(ROOT, "experiments/go/results_factored_katago.json")

STOCK = "/home/antigravity/bench_sweep/rl_sweep/pachi_go/katago_src/cpp/katago"
FACTORED = "/home/antigravity/bench_sweep/rl_sweep/pachi_go/katago_factored_src/cpp/katago_factored"
MODEL = "/home/antigravity/bench_sweep/rl_sweep/pachi_go/kata9x9-b18c384nbt-20231025.bin.gz"
CFG = "/home/antigravity/bench_sweep/rl_sweep/pachi_go/katago_src/cpp/configs/gtp_example.cfg"

# Exact 4-quadrant Benson-walled 9x9 split endgame (matching run_go_matches.py / results_sota_go.json)
SPLIT_9X9_BOARD = [
    list("..BBBBBB."),
    list("W.BB.BB.."),
    list("WWWBBBWWW"),
    list(".WWBBBWW."),
    list("WWWBBBWWW"),
    list(".WWBBBWW."),
    list("WWWBBBWWW"),
    list("W.BB.BBWW"),
    list("W.BBBBB.W"),
]
COLS = "ABCDEFGHJ"
SPLIT_9X9_QUADS = {
    "NW": [(r, c) for r in (0, 1) for c in (0, 1, 2)],
    "NE": [(r, c) for r in (0, 1) for c in (6, 7, 8)],
    "SW": [(r, c) for r in (7, 8) for c in (0, 1, 2)],
    "SE": [(r, c) for r in (7, 8) for c in (6, 7, 8)],
}
SPLIT_9X9_HOTTEST = ["NW", "NE", "SE"]

# Real harvested 9x9 KataGo game (71 plies, final Tromp-Taylor score B+1.5, living groups from ply 28+)
REAL_9X9_GAME_MOVES = [
    ("B", "F6"), ("W", "D6"), ("B", "E4"), ("W", "C5"), ("B", "D3"), ("W", "G4"),
    ("B", "H5"), ("W", "F3"), ("B", "H4"), ("W", "D2"), ("B", "C4"), ("W", "C2"),
    ("B", "B5"), ("W", "B6"), ("B", "B3"), ("W", "A5"), ("B", "B4"), ("W", "E3"),
    ("B", "F5"), ("W", "D5"), ("B", "D4"), ("W", "E7"), ("B", "G2"), ("W", "F2"),
    ("B", "G3"), ("W", "E1"), ("B", "B2"), ("W", "C1"), ("B", "G1"), ("W", "F1"),
    ("B", "F8"), ("W", "F7"), ("B", "G7"), ("W", "G8"), ("B", "H8"), ("W", "F4"),
    ("B", "G9"), ("W", "E8"), ("B", "E5"), ("W", "E9"), ("B", "C7"), ("W", "B7"),
    ("B", "C8"), ("W", "B8"), ("B", "B9"), ("W", "C9"), ("B", "D9"), ("W", "D8"),
    ("B", "E6"), ("W", "C9"), ("B", "A4"), ("W", "G5"), ("B", "G6"), ("W", "B1"),
    ("B", "A6"), ("W", "A7"), ("B", "A5"), ("W", "A9"), ("B", "A2"), ("W", "F9"),
    ("B", "G8"), ("W", "A1"), ("B", "C3"), ("W", "B9"), ("B", "H3"), ("W", "C6"),
    ("B", "pass"), ("W", "D7"), ("B", "H6"), ("W", "pass"), ("B", "pass"),
]

# Benson-decided 9x9 living-group endgame (Black owns 47 Benson-settled intersections, komi 5.5 -> maxWhiteScore=-7.5 < 0;
# still has a large open 25-cell contested lower-right region so endgame_decomp doesn't trivialize it, isolating Benson!)
BENSON_DECIDED_9X9_BOARD = [
    list(".BBBBBBBB"),
    list("BB.BB.BB."),
    list("BBBBBBBBB"),
    list("BB.BBBBBB"),
    list("BBBBBB..."),
    list("BBBB....."),
    list("BBB..W.W."),
    list("BB...WWWW"),
    list("BB...W.W."),
]


def to_gtp(r, c):
    return f"{COLS[c]}{9 - r}"


def board_to_setup_cmds(board, komi):
    cmds = ["boardsize 9", "clear_board", f"komi {komi}"]
    for r in range(9):
        for c in range(9):
            ch = board[r][c]
            if ch in ("B", "W"):
                cmds.append(f"play {ch} {to_gtp(r, c)}")
    return cmds


def moves_to_setup_cmds(moves, komi):
    cmds = ["boardsize 9", "clear_board", f"komi {komi}"]
    for col, mv in moves:
        cmds.append(f"play {col} {mv}")
    return cmds


def parse_factor_stats(s):
    out = {}
    for tok in s.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            try:
                out[k] = int(v)
            except ValueError:
                out[k] = v
    return out


def parse_debug_stderr(err_text):
    """Extract Time taken, Root visits, New playouts, NN rows, PV length from genmove_debug stderr."""
    info = {
        "time_taken_s": None,
        "root_visits": None,
        "new_playouts": None,
        "nn_rows": None,
        "pv_len": 0,
        "pv": "",
    }
    for ln in err_text.splitlines():
        s = ln.strip()
        if s.startswith("Time taken:"):
            try:
                info["time_taken_s"] = float(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("Root visits:"):
            try:
                info["root_visits"] = int(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("New playouts:"):
            try:
                info["new_playouts"] = int(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("NN rows:"):
            try:
                info["nn_rows"] = int(s.split(":", 1)[1].strip())
            except ValueError:
                pass
        elif s.startswith("PV:"):
            pv = s.split(":", 1)[1].strip()
            info["pv"] = pv
            info["pv_len"] = len(pv.split()) if pv else 0
    return info


class PersistentGTP:
    """Persistent GTP engine with synchronized stderr capture for genmove_debug metrics."""

    def __init__(self, bin_path, override_cfg, is_factored=False):
        self.bin_path = bin_path
        self.is_factored = is_factored
        self.proc = subprocess.Popen(
            [bin_path, "gtp", "-model", MODEL, "-config", CFG, "-override-config", override_cfg],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        self._err_lock = threading.Lock()
        self._err_buf = []
        self._err_thread = threading.Thread(target=self._drain_stderr, daemon=True)
        self._err_thread.start()
        # Synchronize startup
        self.send("name")

    def _drain_stderr(self):
        for ln in self.proc.stderr:
            with self._err_lock:
                self._err_buf.append(ln)

    def clear_stderr(self):
        with self._err_lock:
            self._err_buf.clear()

    def grab_stderr(self):
        # Tiny yield to ensure stderr pipe flushed after stdout response
        time.sleep(0.005)
        with self._err_lock:
            txt = "".join(self._err_buf)
            self._err_buf.clear()
            return txt

    def send(self, command):
        self.proc.stdin.write(command.strip() + "\n")
        self.proc.stdin.flush()
        lines = []
        while True:
            ln = self.proc.stdout.readline()
            if not ln:
                break
            if ln.strip() == "":
                if lines:
                    break
                continue
            lines.append(ln.rstrip("\n"))
        resp = "\n".join(lines)
        if resp.startswith("?"):
            raise RuntimeError(f"GTP error on {command!r}: {resp}")
        return resp[1:].strip() if resp.startswith("=") else resp

    def genmove_debug(self, color):
        self.clear_stderr()
        t0 = time.time()
        mv = self.send(f"genmove_debug {color}").split()[0]
        wall_s = time.time() - t0
        err_txt = self.grab_stderr()
        dbg = parse_debug_stderr(err_txt)
        dbg["wall_s"] = wall_s
        return mv, dbg

    def factor_stats(self):
        if not self.is_factored:
            return {}
        return parse_factor_stats(self.send("kata-factor-stats"))

    def clear_factor_stats(self):
        if self.is_factored:
            self.send("kata-clear-factor-stats")

    def close(self):
        try:
            self.send("quit")
        except Exception:
            pass
        try:
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


def save_results(results):
    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)


def run_benchmark_c():
    print("=== Benchmark C: 9x9 Benson-Walled 4-Quadrant Split Endgame Exactness ===", flush=True)
    ov = (
        "numSearchThreads=1,maxVisits=200,"
        "allowResignation=false,searchFactorAfterOnePass=1.0,"
        "searchFactorAfterTwoPass=1.0,searchFactorWhenWinning=1.0,"
        "logAllGTPCommunication=false,logSearchInfo=false,logToStderr=false"
    )
    setup = board_to_setup_cmds(SPLIT_9X9_BOARD, 0.5)

    out = {"komi": 0.5, "maxVisits": 200, "hottest_quadrants": SPLIT_9X9_HOTTEST}
    for name, bpath, is_fact in [("stock_katago", STOCK, False), ("factored_katago", FACTORED, True)]:
        eng = PersistentGTP(bpath, ov, is_factored=is_fact)
        try:
            for cmd in setup:
                eng.send(cmd)
            eng.send("clear_cache")
            if is_fact:
                eng.clear_factor_stats()
            mv, dbg = eng.genmove_debug("B")
            fstats = eng.factor_stats()
            quad = next((qn for qn, cs in SPLIT_9X9_QUADS.items() if any(to_gtp(*v) == mv.upper() for v in cs)), "OTHER")
            out[name] = {
                "move": mv,
                "quadrant": quad,
                "matches_hottest": quad in SPLIT_9X9_HOTTEST,
                "time_taken_s": round(dbg["time_taken_s"], 6) if dbg["time_taken_s"] is not None else round(dbg["wall_s"], 6),
                "wall_s": round(dbg["wall_s"], 6),
                "nn_evals": dbg["nn_rows"],
                "root_visits": dbg["root_visits"],
                "factor_stats": fstats,
            }
            print(f"  {name}: move={mv} quad={quad} hottest={quad in SPLIT_9X9_HOTTEST} "
                  f"time={out[name]['time_taken_s']:.6f}s nn_evals={dbg['nn_rows']} stats={fstats}", flush=True)
        finally:
            eng.close()

    t_s = out["stock_katago"]["time_taken_s"]
    t_f = max(out["factored_katago"]["time_taken_s"], 1e-6)
    out["speedup_x"] = round(t_s / t_f, 1)
    print(f"  => Benchmark C speedup: {out['speedup_x']}x ({t_s:.4f}s -> {t_f:.6f}s)", flush=True)
    return out


def load_results():
    if os.path.exists(OUT_JSON):
        try:
            with open(OUT_JSON, "r") as f:
                return json.load(f)
        except Exception:
            pass
    return {
        "metadata": {
            "stock_binary": STOCK,
            "factored_binary": FACTORED,
            "model": MODEL,
            "config": CFG,
            "backend": "EIGEN",
            "compiler_flags": "-O3 -march=native -mfpmath=sse -DNDEBUG -std=gnu++14",
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        }
    }


def run_benchmark_b(results, visits_list=None, pos_filter=None):
    if visits_list is None:
        visits_list = [200, 500, 1000]
    print(f"\n=== Benchmark B: Position Speedup Suite (visits={visits_list}, filter={pos_filter}) ===", flush=True)
    base_ov = (
        "numSearchThreads=1,"
        "allowResignation=false,searchFactorAfterOnePass=1.0,"
        "searchFactorAfterTwoPass=1.0,searchFactorWhenWinning=1.0,"
        "logAllGTPCommunication=false,logSearchInfo=false,logToStderr=false"
    )

    positions = [
        {
            "id": "empty_9x9_opening",
            "desc": "Empty 9x9 opening (full 8-fold D4 symmetry)",
            "type": "single",
            "setup": ["boardsize 9", "clear_board", "komi 5.5"],
            "to_move": "B",
        },
        {
            "id": "symmetric_rotated_opening_180",
            "desc": "Symmetric 9x9 opening pair: warm 1.E5 2.D4 then evaluate 180-deg rotated 1.E5 2.F6",
            "type": "rotated_pair",
            "setup_warm": ["boardsize 9", "clear_board", "komi 5.5", "play B E5", "play W D4"],
            "setup_query": ["boardsize 9", "clear_board", "komi 5.5", "play B E5", "play W F6"],
            "to_move": "B",
        },
        {
            "id": "split_9x9_benson_endgame",
            "desc": "4-quadrant Benson-walled 9x9 split endgame (komi 0.5)",
            "type": "single",
            "setup": board_to_setup_cmds(SPLIT_9X9_BOARD, 0.5),
            "to_move": "B",
        },
        {
            "id": "benson_decided_9x9_midgame",
            "desc": "Benson-certified living-group 9x9 midgame/endgame (53 Benson B + 10 Benson W cells + 18-cell open fight, komi 5.5)",
            "type": "single",
            "setup": board_to_setup_cmds(BENSON_DECIDED_9X9_BOARD, 5.5),
            "to_move": "B",
        },
        {
            "id": "real_9x9_late_endgame_ply58",
            "desc": "Real harvested KataGo 9x9 game at ply 58 (living groups + contested yose, komi 5.5)",
            "type": "single",
            "setup": moves_to_setup_cmds(REAL_9X9_GAME_MOVES[:58], 5.5),
            "to_move": "B",
        },
    ]

    if pos_filter:
        positions = [p for p in positions if p["id"] in pos_filter]

    b_out = results.setdefault("benchmark_b_positions", {})

    for v in visits_list:
        ov = f"{base_ov},maxVisits={v}"
        e_stock = PersistentGTP(STOCK, ov, is_factored=False)
        e_fact = PersistentGTP(FACTORED, ov, is_factored=True)
        try:
            for pos in positions:
                pid = pos["id"]
                if pid not in b_out:
                    b_out[pid] = {"description": pos["desc"], "runs": {}}
                print(f"  [{pid} @ {v} visits]", flush=True)

                run_entry = {}
                for ename, eng in [("stock", e_stock), ("factored", e_fact)]:
                    eng.send("clear_cache")
                    if pos["type"] == "single":
                        for cmd in pos["setup"]:
                            eng.send(cmd)
                        eng.clear_factor_stats()
                        mv, dbg = eng.genmove_debug(pos["to_move"])
                        fstats = eng.factor_stats()
                    else:
                        for cmd in pos["setup_warm"]:
                            eng.send(cmd)
                        eng.clear_factor_stats()
                        _, _ = eng.genmove_debug(pos["to_move"])
                        for cmd in pos["setup_query"]:
                            eng.send(cmd)
                        eng.clear_factor_stats()
                        mv, dbg = eng.genmove_debug(pos["to_move"])
                        fstats = eng.factor_stats()

                    t_taken = dbg["time_taken_s"] if dbg["time_taken_s"] is not None else dbg["wall_s"]
                    run_entry[ename] = {
                        "move": mv,
                        "time_taken_s": round(t_taken, 6),
                        "wall_s": round(dbg["wall_s"], 6),
                        "nn_evals": dbg["nn_rows"],
                        "root_visits": dbg["root_visits"],
                        "pv_len": dbg["pv_len"],
                        "factor_stats": fstats,
                    }
                    print(f"    {ename:8s}: mv={mv:4s} time={t_taken:8.4f}s nn_evals={str(dbg['nn_rows']):4s} "
                          f"visits={dbg['root_visits']} pv_len={dbg['pv_len']} stats={fstats}", flush=True)

                ts = run_entry["stock"]["time_taken_s"]
                tf = max(run_entry["factored"]["time_taken_s"], 1e-6)
                nns = run_entry["stock"]["nn_evals"] or 0
                nnf = run_entry["factored"]["nn_evals"] or 0
                run_entry["wall_speedup_x"] = round(ts / tf, 2)
                run_entry["nn_reduction_pct"] = round(100.0 * (nns - nnf) / max(nns, 1), 2)
                b_out[pid]["runs"][str(v)] = run_entry
                save_results(results)
        finally:
            e_stock.close()
            e_fact.close()

    return b_out


def parse_score_margin_black(score_str):
    """Parse 'B+5.5' -> +5.5, 'W+3.5' -> -3.5, '0' -> 0.0."""
    s = score_str.strip().upper()
    if s.startswith("B+"):
        try:
            return float(s[2:])
        except ValueError:
            return 0.0
    if s.startswith("W+"):
        try:
            return -float(s[2:])
        except ValueError:
            return 0.0
    return 0.0


def recompute_match_summary(match_out):
    games = match_out["games"]
    if not games:
        return
    n_done = len(games)
    fact_wins = sum(1 for g in games if g["factored_won"])
    draws = sum(1 for g in games if g["winner"] == "D")
    stock_wins = n_done - fact_wins - draws
    fact_wins_b = sum(1 for g in games if g["factored_won"] and g["factored_color"] == "B")
    fact_wins_w = sum(1 for g in games if g["factored_won"] and g["factored_color"] == "W")
    tot_margin = sum(g["factored_score_margin"] for g in games)
    tot_f_time = sum(g["time_factored_s"] for g in games)
    tot_s_time = sum(g["time_stock_s"] for g in games)
    tot_f_moves = sum(g.get("moves_factored", max(g["plies"] // 2, 1)) for g in games)
    tot_s_moves = sum(g.get("moves_stock", max(g["plies"] // 2, 1)) for g in games)
    tot_f_nn = sum(g["nn_evals_factored"] for g in games)
    tot_s_nn = sum(g["nn_evals_stock"] for g in games)
    tot_f_vis = sum(g["total_visits_factored"] for g in games)
    tot_s_vis = sum(g["total_visits_stock"] for g in games)

    agg = {
        "total_nn_evals": 0,
        "total_nn_queries": 0,
        "exact_nn_cache_hits": 0,
        "d4_nn_cache_hits": 0,
        "benson_nn_evals_skipped": 0,
        "benson_futile_pruned": 0,
        "internal_sym_pruned": 0,
        "endgame_decomp_solves": 0,
        "endgame_decomp_nn_skipped": 0,
    }
    for g in games:
        fs = g.get("factor_stats", {})
        for k in agg:
            agg[k] += fs.get(k, 0)

    total_q = max(agg["total_nn_queries"], 1)
    match_out["num_games"] = n_done
    match_out["summary"] = {
        "games_completed": n_done,
        "factored_wins": fact_wins,
        "stock_wins": stock_wins,
        "draws": draws,
        "factored_win_rate_pct": round(100.0 * fact_wins / n_done, 2),
        "factored_wins_as_black": fact_wins_b,
        "factored_wins_as_white": fact_wins_w,
        "avg_score_margin_factored": round(tot_margin / n_done, 2),
        "total_time_factored_s": round(tot_f_time, 2),
        "total_time_stock_s": round(tot_s_time, 2),
        "avg_time_per_move_factored_s": round(tot_f_time / max(tot_f_moves, 1), 4),
        "avg_time_per_move_stock_s": round(tot_s_time / max(tot_s_moves, 1), 4),
        "total_nn_evals_factored": tot_f_nn,
        "total_nn_evals_stock": tot_s_nn,
        "total_root_visits_factored": tot_f_vis,
        "total_root_visits_stock": tot_s_vis,
        "visits_multiplier_factored_over_stock": round(tot_f_vis / max(tot_s_vis, 1), 2),
        "d4_cache_hit_rate_pct": round(100.0 * agg["d4_nn_cache_hits"] / total_q, 2),
        "total_cache_hit_rate_pct": round(
            100.0 * (agg["d4_nn_cache_hits"] + agg["exact_nn_cache_hits"]) / total_q, 2
        ),
        "aggregate_factor_stats": agg,
    }


def run_benchmark_a(results, start_game=0, end_game=20, max_time=0.5):
    print(f"\n=== Benchmark A: Head-to-Head 9x9 GTP Match (games {start_game+1}..{end_game}, maxTime={max_time}s/move) ===", flush=True)
    ov = (
        f"numSearchThreads=1,maxTime={max_time},maxVisits=2000,"
        "allowResignation=false,searchFactorAfterOnePass=1.0,"
        "searchFactorAfterTwoPass=1.0,searchFactorWhenWinning=1.0,"
        "logAllGTPCommunication=false,logSearchInfo=false,logToStderr=false"
    )

    match_out = results.get("benchmark_a_head_to_head")
    if match_out is None or start_game == 0:
        match_out = {
            "num_games": end_game,
            "max_time_per_move_s": max_time,
            "max_visits_cap": 2000,
            "num_search_threads": 1,
            "komi": 5.5,
            "rules": "tromp-taylor",
            "games": [],
        }
        results["benchmark_a_head_to_head"] = match_out
    games = match_out["games"]
    # Keep only games before start_game if restarting a slice
    games[:] = [g for g in games if g["game"] <= start_game]

    e_stock = PersistentGTP(STOCK, ov, is_factored=False)
    e_fact = PersistentGTP(FACTORED, ov, is_factored=True)

    try:
        for g in range(start_game, end_game):
            fact_is_black = (g % 2 == 0)
            eb, ew = (e_fact, e_stock) if fact_is_black else (e_stock, e_fact)
            for e in (eb, ew):
                e.send("boardsize 9")
                e.send("clear_board")
                e.send("komi 5.5")
            e_fact.clear_factor_stats()

            passes = 0
            moves = []
            g_fact_time = 0.0
            g_stock_time = 0.0
            g_fact_moves = 0
            g_stock_moves = 0
            g_stock_nn = 0
            g_fact_visits = 0
            g_stock_visits = 0

            for ply in range(160):
                col = "B" if (ply % 2 == 0) else "W"
                cur, opp = (eb, ew) if col == "B" else (ew, eb)
                mv, dbg = cur.genmove_debug(col)
                dt = dbg["time_taken_s"] if dbg["time_taken_s"] is not None else dbg["wall_s"]
                if cur is e_fact:
                    g_fact_time += dt
                    g_fact_moves += 1
                    g_fact_visits += dbg["root_visits"] or 0
                else:
                    g_stock_time += dt
                    g_stock_moves += 1
                    g_stock_nn += dbg["nn_rows"] or 0
                    g_stock_visits += dbg["root_visits"] or 0

                moves.append(f"{col}:{mv}")
                opp.send(f"play {col} {mv}")
                if mv.lower() == "pass":
                    passes += 1
                    if passes >= 2:
                        break
                else:
                    passes = 0

            sc_s = e_stock.send("final_score")
            sc_f = e_fact.send("final_score")
            fstats = e_fact.factor_stats()

            margin_black = parse_score_margin_black(sc_s)
            margin_fact = margin_black if fact_is_black else -margin_black
            winner = "B" if sc_s.startswith("B+") else ("W" if sc_s.startswith("W+") else "D")
            fact_won = False if winner == "D" else ((winner == "B") if fact_is_black else (winner == "W"))
            g_fact_nn = fstats.get("total_nn_evals", 0)

            game_rec = {
                "game": g + 1,
                "factored_color": "B" if fact_is_black else "W",
                "plies": len(moves),
                "moves_factored": g_fact_moves,
                "moves_stock": g_stock_moves,
                "score_stock": sc_s,
                "score_factored": sc_f,
                "scores_agree": sc_s == sc_f,
                "winner": winner,
                "factored_won": fact_won,
                "factored_score_margin": round(margin_fact, 1),
                "time_factored_s": round(g_fact_time, 3),
                "time_stock_s": round(g_stock_time, 3),
                "avg_move_time_factored_s": round(g_fact_time / max(g_fact_moves, 1), 4),
                "avg_move_time_stock_s": round(g_stock_time / max(g_stock_moves, 1), 4),
                "nn_evals_factored": g_fact_nn,
                "nn_evals_stock": g_stock_nn,
                "total_visits_factored": g_fact_visits,
                "total_visits_stock": g_stock_visits,
                "factor_stats": fstats,
            }
            games.append(game_rec)
            print(
                f"  Game {g+1:2d}/{end_game} (Factored={'B' if fact_is_black else 'W'}): "
                f"plies={len(moves):2d} score={sc_s:7s} {'WIN ' if fact_won else 'LOSS'} "
                f"| t: F={g_fact_time:5.2f}s S={g_stock_time:5.2f}s "
                f"| visits: F={g_fact_visits:5d} S={g_stock_visits:4d} "
                f"| NN: F={g_fact_nn:3d} S={g_stock_nn:3d} "
                f"| D4={fstats.get('d4_nn_cache_hits',0)} BensonSkip={fstats.get('benson_nn_evals_skipped',0)} "
                f"Decomp={fstats.get('endgame_decomp_solves',0)}",
                flush=True,
            )

            recompute_match_summary(match_out)
            save_results(results)
    finally:
        e_stock.close()
        e_fact.close()

    print("\n=== Benchmark A Summary ===", flush=True)
    print(json.dumps(match_out["summary"], indent=2), flush=True)
    return match_out


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", default="all", choices=["all", "c", "b", "a"])
    ap.add_argument("--visits", default="200,500,1000")
    ap.add_argument("--pos", default="")
    ap.add_argument("--start-game", type=int, default=0)
    ap.add_argument("--end-game", type=int, default=20)
    ap.add_argument("--max-time", type=float, default=0.5)
    args = ap.parse_args()

    results = load_results()
    t0 = time.time()

    if args.stage in ("all", "c"):
        results["benchmark_c_split9x9"] = run_benchmark_c()
        save_results(results)

    if args.stage in ("all", "b"):
        vlist = [int(x) for x in args.visits.split(",") if x.strip()]
        pfilt = set(x.strip() for x in args.pos.split(",") if x.strip()) or None
        run_benchmark_b(results, visits_list=vlist, pos_filter=pfilt)
        save_results(results)

    if args.stage in ("all", "a"):
        run_benchmark_a(results, start_game=args.start_game, end_game=args.end_game, max_time=args.max_time)
        save_results(results)

    print(f"\nStage '{args.stage}' complete in {time.time() - t0:.2f}s. Saved to {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
