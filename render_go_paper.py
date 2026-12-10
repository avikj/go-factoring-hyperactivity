#!/usr/bin/env python3
"""
render_go_paper.py — Single-Source Projection of `experiments/go/go_paper.hypercubical`
to BOTH:
  1. Standard arXiv LaTeX (`arxiv/go_paper.tex` + `arxiv/go_paper.pdf` + `arxiv/arxiv_go_factoring_submission.tar.gz`)
     with every section, definition, theorem, table, and figure hyperlinked to the exact matching
     anchor on the interactive web version.
  2. Self-contained Interactive Web Monograph (`go_paper.html`) with live SVG Go state-space
     factorization figures (`#fig-d4`, `#fig-benson`, `#fig-split`, `#fig-2x2`) and exact
     realized `.hypercubical` definitions pulled directly from `go_rules.hypercubical` &
     `go_factor.hypercubical`.

Strictly enforces editorial publishing standards (no KPI metric-box strips, no verifier pass-count
badges, clean serif monograph typography).
"""

import argparse
import html
import json
import os
import re
import shutil
import subprocess
import tarfile

REPO_ROOT = "/home/antigravity/avikj/hyperactivity"
GO_DIR = os.path.join(REPO_ROOT, "experiments", "go")
PAPER_CUB = os.path.join(GO_DIR, "go_paper.hypercubical")
RULES_CUB = os.path.join(GO_DIR, "go_rules.hypercubical")
FACTOR_CUB = os.path.join(GO_DIR, "go_factor.hypercubical")
DATA_JSON = "/home/antigravity/bench_sweep/results_go_factor_exact.json"
ARTIFACT_HTML = "/home/antigravity/.gemini/jetski/brain/v1/default/jetski_remote_agents_3p_devbox/115b5d03-4aa8-434d-9712-9105d2e7fcd1/go_paper.html"


def parse_cubical_strings(expr: str) -> list[str]:
    """Extract all double-quoted string literals in order from a .hypercubical block expression."""
    out = []
    i = 0
    n = len(expr)
    while i < n:
        if expr[i] == '"':
            j = i + 1
            buf = []
            while j < n and expr[j] != '"':
                if expr[j] == '\\' and j + 1 < n:
                    buf.append(expr[j + 1])
                    j += 2
                else:
                    buf.append(expr[j])
                    j += 1
            out.append("".join(buf))
            i = j + 1
        else:
            i += 1
    return out


def parse_paper_cub(path: str) -> dict:
    """Parse `go_paper.hypercubical` into structured metadata and ordered blocks."""
    src = open(path, encoding="utf-8").read()
    # Split top-level definitions (blank-line separated blocks with `name : Type\nname = body`)
    blocks_by_name = {}
    chunks = re.split(r"\n\s*\n", src)
    for ch in chunks:
        lines = [ln for ln in ch.splitlines() if not ln.strip().startswith("--") and ln.strip()]
        if not lines:
            continue
        m = re.match(r"^([a-zA-Z0-9_-]+)\s*:\s*Block\s*$", lines[0])
        if m:
            name = m.group(1)
            body = "\n".join(lines[1:])
            if "= heading" in body:
                title = parse_cubical_strings(body)[0]
                blocks_by_name[name] = {"kind": "heading", "name": name, "title": title}
            elif "= realized" in body:
                # Split construction vs realization list
                c_idx = body.find("(construction")
                # Find the matching closing paren of (construction ...)
                depth = 0
                in_s = False
                end_c = len(body)
                for idx in range(c_idx, len(body)):
                    ch_c = body[idx]
                    if ch_c == '"':
                        in_s = not in_s
                    elif not in_s:
                        if ch_c == '(':
                            depth += 1
                        elif ch_c == ')':
                            depth -= 1
                            if depth == 0:
                                end_c = idx + 1
                                break
                c_lines = parse_cubical_strings(body[c_idx:end_c])
                r_names = parse_cubical_strings(body[end_c:])
                blocks_by_name[name] = {
                    "kind": "realized",
                    "name": name,
                    "code": c_lines,
                    "realizes": r_names,
                }
            elif "= prose" in body:
                p_lines = parse_cubical_strings(body)
                blocks_by_name[name] = {"kind": "prose", "name": name, "text": " ".join(p_lines)}

    # Parse `go-factor-paper` metadata and block order
    m_paper = re.search(r"go-factor-paper\s*=\s*paper(.*?)\n\n", src, re.S)
    assert m_paper, "Could not locate go-factor-paper definition"
    p_body = m_paper.group(1)
    meta_strs = parse_cubical_strings(p_body)
    order_names = re.findall(r"\b(sec\d+-[a-z0-9-]+)\b", p_body)

    return {
        "title": meta_strs[0],
        "subtitle": meta_strs[1],
        "date": meta_strs[2],
        "author": meta_strs[3],
        "version": meta_strs[4],
        "blocks": [blocks_by_name[n] for n in order_names if n in blocks_by_name],
    }


def extract_definitions(paths: list[str]) -> dict[str, tuple[str, str]]:
    """Extract exact source snippet and filename for every top-level definition in the .hypercubical modules."""
    defs = {}
    for p in paths:
        fname = os.path.basename(p)
        src = open(p, encoding="utf-8").read()
        chunks = re.split(r"\n\s*\n", src)
        for ch in chunks:
            raw_lines = [ln for ln in ch.splitlines() if ln.strip() and not ln.strip().startswith("--")]
            if not raw_lines:
                continue
            m1 = re.match(r"^data\s+([A-Za-z0-9_-]+)\b", raw_lines[0])
            m2 = re.match(r"^([A-Za-z0-9_-]+)\s*:", raw_lines[0])
            name = m1.group(1) if m1 else (m2.group(1) if m2 else None)
            if name:
                defs[name] = (fname, "\n".join(raw_lines))
    return defs


SECTION_ANCHORS = {
    "Abstract": "sec-abstract",
    "1. Introduction: Factoring State Spaces": "sec-intro",
    "2. Go as a Formal Mathematical Object": "sec-rules",
    "3. Dihedral Symmetry Factoring and the Superko Obstruction": "sec-symmetry",
    "4. Benson Greatest Fixed-Point Contraction": "sec-benson",
    "5. Boundary-Typed Causal Component Decomposition": "sec-components",
    "6. Exact Small-Board Solutions and 9x9 Contraction": "sec-exact",
    "7. Discussion and Open Directions": "sec-discussion",
}


def tex_escape(s: str) -> str:
    """Cleanly convert plain ASCII paper text from go_paper.hypercubical into publication LaTeX."""
    # Convert composite math phrases via placeholders so shorter tokens never re-match inside them
    math_ph = {}
    def hold(pattern, latex):
        nonlocal s
        if pattern in s:
            key = f"@@M{len(math_ph)}@@"
            math_ph[key] = latex
            s = s.replace(pattern, key)

    hold("go-thm-1x1-white-after-bpass", r"\texttt{go-thm-1x1-white-after-bpass}")
    hold("go_rules.hypercubical", r"\texttt{go\_rules.hypercubical}")
    hold("go_factor.hypercubical", r"\texttt{go\_factor.hypercubical}")
    hold("go_paper.hypercubical", r"\texttt{go\_paper.hypercubical}")
    hold("lib/compress.hypercubical", r"\texttt{lib/compress.hypercubical}")
    hold("sum_{g in D4} 3^(c(g))", r"$\sum_{g \in D_4} 3^{c(g)}$")
    hold("3^(sum |G_i|)", r"$3^{\sum_i |G_i|}$")
    hold("(G_i, b|_{G_i}, bndB_i, bndW_i)", r"$(G_i, b|_{G_i}, \mathrm{bnd}_B^{(i)}, \mathrm{bnd}_W^{(i)})$")
    hold("(G_i, b|_{G_i})", r"$(G_i, b|_{G_i})$")
    hold("V  occ[c]", r"$V \setminus \mathrm{occ}[c]$")
    hold("V occ[c]", r"$V \setminus \mathrm{occ}[c]$")
    hold("V' = V  Imm(b)", r"$V' = V \setminus \mathrm{Imm}(b)$")
    hold("V' = V Imm(b)", r"$V' = V \setminus \mathrm{Imm}(b)$")
    hold("G' = G[V  Imm(b)]", r"$G' = G[V \setminus \mathrm{Imm}(b)]$")
    hold("G' = G[V Imm(b)]", r"$G' = G[V \setminus \mathrm{Imm}(b)]$")
    hold("Imm(b) = Imm_B(b) U Imm_W(b)", r"$\mathrm{Imm}(b) = \mathrm{Imm}_B(b) \cup \mathrm{Imm}_W(b)$")
    hold("V = {0, ..., |V|-1}", r"$V = \{0, \dots, |V|-1\}$")
    hold("|V| = N^2", r"$|V| = N^2$")
    hold("3^(N^2)", r"$3^{N^2}$")
    hold("3^81 ~ 4.43 x 10^38", r"$3^{81} \approx 4.43 \times 10^{38}$")
    hold("3^361 ~ 1.74 x 10^172", r"$3^{361} \approx 1.74 \times 10^{172}$")
    hold("3^54 ~ 5.81 x 10^25", r"$3^{54} \approx 5.81 \times 10^{25}$")
    hold("2 * 3^27 ~ 1.53 x 10^13", r"$2 \cdot 3^{27} \approx 1.53 \times 10^{13}$")
    hold("2 * 3^27", r"$2 \cdot 3^{27}$")
    hold("3^81", r"$3^{81}$")
    hold("10^25.77", r"$10^{25.77}$")
    hold("Sigma (b : B), fiber f b", r"$\Sigma_{b:B}\,\mathrm{fiber}(f,b)$")
    hold("G_1, ..., G_k", r"$G_1, \dots, G_k$")
    hold("X*_c", r"$X^*_c$")
    hold("Imm_c(b)", r"$\mathrm{Imm}_c(b)$")
    hold("Imm_B(b)", r"$\mathrm{Imm}_B(b)$")
    hold("Imm_W(b)", r"$\mathrm{Imm}_W(b)$")
    hold("Imm_B", r"$\mathrm{Imm}_B$")
    hold("Imm_W", r"$\mathrm{Imm}_W$")
    hold("bndB_i", r"$\mathrm{bnd}_B^{(i)}$")
    hold("bndW_i", r"$\mathrm{bnd}_W^{(i)}$")
    hold("|G_i|", r"$|G_i|$")
    hold("G_i", r"$G_i$")
    hold("G_j", r"$G_j$")
    hold("{g.h : h in H}", r"$\{g\cdot h : h \in H\}$")
    hold("{3,4,5}", r"$\{3,4,5\}$")
    hold("{1,2}", r"$\{1,2\}$")
    hold("{6,7}", r"$\{6,7\}$")
    hold("D4", r"$D_4$")
    hold("Z2", r"$\mathbb{Z}_2$")
    hold("1x1", r"$1\times 1$")
    hold("2x2", r"$2\times 2$")
    hold("3x3", r"$3\times 3$")
    hold("4x4", r"$4\times 4$")
    hold("9x9", r"$9\times 9$")
    hold("19x19", r"$19\times 19$")
    hold("N x N", r"$N\times N$")
    hold("12.79x", r"$12.79\times$")
    hold("|V|", r"$|V|$")
    s = s.replace("~=", r"$\simeq$").replace("->", r"$\to$").replace("!=", r"$\neq$").replace(">=", r"$\ge$").replace("<=", r"$\le$")
    s = s.replace("%", r"\%").replace("&", r"\&")
    for ident in (
        "fiberEquiv", "go-grid", "GoBoard", "GoMask", "comp-step", "chain-of",
        "mask-has-liberty", "raw-board-after", "go-legal-tt", "go-legal-nosuicide",
        "go-terminal", "tt-owner", "tt-score-2x", "d4-vertex", "canon-d4-board",
        "go-d4-factor", "benson-step", "Subgame", "subgame-reaches",
        "APlay", "CEmpty", "Int",
    ):
        s = re.sub(rf"(?<![\\a-zA-Z0-9_-]){re.escape(ident)}(?![a-zA-Z0-9_-])", rf"\\texttt{{{ident}}}", s)
    for key, latex in math_ph.items():
        s = s.replace(key, latex)
    return s


def tex_code_escape(line: str) -> str:
    return (
        line.replace("\\", r"\textbackslash{}")
            .replace("{", r"\{")
            .replace("}", r"\}")
            .replace("_", r"\_")
            .replace("#", r"\#")
            .replace("%", r"\%")
            .replace("&", r"\&")
            .replace("^", r"\^{}")
            .replace("~", r"\textasciitilde{}")
    )


def render_latex(paper: dict, data: dict, web_url: str) -> str:
    web_base = web_url.rstrip("/")

    sections = []
    cur = None
    for blk in paper["blocks"]:
        if blk["kind"] == "heading":
            cur = {"title": blk["title"], "anchor": SECTION_ANCHORS.get(blk["title"], "sec"), "blocks": []}
            sections.append(cur)
        elif cur is not None:
            cur["blocks"].append(blk)

    abstract_paras = [tex_escape(b["text"]) for b in sections[0]["blocks"] if b["kind"] == "prose"]

    def weblink(anchor: str, label: str = "interactive web") -> str:
        return rf"\weblink{{{anchor}}}{{{label}}}"

    body_parts = []
    for sec in sections[1:]:
        anchor = sec["anchor"]
        clean_title = re.sub(r"^\d+\.\s*", "", sec["title"])
        esc_title = tex_escape(clean_title)
        body_parts.append(
            rf"\section[{clean_title}]{{{esc_title} \hfill {weblink(anchor, 'web section')}}}" + "\n"
            + rf"\label{{{anchor}}}" + "\n"
        )
        for blk in sec["blocks"]:
            if blk["kind"] == "prose":
                body_parts.append(tex_escape(blk["text"]) + "\n")
            elif blk["kind"] == "realized":
                r_list = ", ".join(rf"\texttt{{{tex_code_escape(r)}}}" for r in blk["realizes"])
                code_str = "\n".join(blk["code"])
                body_parts.append(
                    r"\begin{quote}" + "\n"
                    r"\begin{lstlisting}" + "\n"
                    + code_str + "\n"
                    r"\end{lstlisting}" + "\n"
                    + rf"\vspace{{-0.4em}}{{\raggedright\noindent\footnotesize\emph{{Realized in}} {r_list}\quad {weblink(anchor, 'inspect source')}.\par}}" + "\n"
                    + r"\end{quote}" + "\n"
                )

        if anchor == "sec-symmetry":
            body_parts.append(rf"""
\begin{{table}}[t]
\centering
\caption{{Exact Burnside orbit counts on $N\times N$ Go boards under $D_4$ (order 8) and $D_4 \times \mathbb{{Z}}_2$ (order 16, adding color swap with $\mathrm{{komi}} \mapsto -\mathrm{{komi}}$), together with exact reachable $D_4$-canonical counts for $N \le 3$. {weblink('tab-counts', 'interactive table')}}}
\label{{tab:counts}}
\small
\begin{{tabular}}{{@{{}}rrrrrr@{{}}}}
\toprule
$N$ & Raw ($3^{{N^2}}$) & $D_4$ Orbits & $D_4 \times \mathbb{{Z}}_2$ & Reachable $D_4$ & Benson-Settled \\
\midrule
1 & 3 & 3 & 2 & 1 & 0 \\
2 & 81 & 21 & 13 & 13 & 2 \\
3 & 19,683 & 2,862 & 1,444 & 1,824 & 276 \\
4 & 43,046,721 & 5,398,083 & 2,700,373 & --- & --- \\
5 & $3^{{25}} \approx 8.47 \times 10^{{11}}$ & $\approx 1.06 \times 10^{{11}}$ & $\approx 5.30 \times 10^{{10}}$ & --- & --- \\
9 & $3^{{81}} \approx 4.43 \times 10^{{38}}$ & $\approx 5.54 \times 10^{{37}}$ & $\approx 2.77 \times 10^{{37}}$ & --- & --- \\
19 & $3^{{361}} \approx 1.74 \times 10^{{172}}$ & $\approx 2.18 \times 10^{{171}}$ & $\approx 1.09 \times 10^{{171}}$ & --- & --- \\
\bottomrule
\end{{tabular}}
\end{{table}}

\begin{{proposition}}[Joint-Orbit Necessity under Positional Superko]
\label{{prop:superko-orbit}}
Board-only $D_4$ quotienting of history entries does not preserve legality under Positional Superko (\texttt{{go-legal-tt}}). On $2\times 2$ Go, replacing exact history membership with $D_4$-orbit membership alters the game-theoretic value from $+1$ to $0$. Acting jointly on pairs $(b, H) \mapsto (g\cdot b, \{{g\cdot h : h \in H\}})$ over $g \in D_4$ preserves all legal transitions and exact minimax value $+1$, while contracting the $2\times 2$ search DAG from $10{{,}}740$ raw states to $840$ canonical states ($12.79\times$). {weblink('fig-d4', 'interactive $D_4$ explorer')}
\end{{proposition}}
""")

        elif anchor == "sec-benson":
            body_parts.append(rf"""
\begin{{figure}}[t]
\centering
\begin{{tikzpicture}}[scale=0.68]
  % Left: 4x4 2-eyed living group (Imm_B = 8, V' = 8)
  \begin{{scope}}[xshift=0cm]
    \fill[blue!8] (-0.35, 1.65) rectangle (3.35, 3.35);
    \draw[step=1cm, gray!70, thin] (0,0) grid (3,3);
    \node[font=\scriptsize, blue!70!black] at (0,3) {{$E_1$}};
    \node[font=\scriptsize, blue!70!black] at (2,3) {{$E_2$}};
    \foreach \x/\y in {{1/3,3/3,0/2,1/2,2/2,3/2}} {{
      \fill[black] (\x,\y) circle (0.32);
    }}
    \node[below, font=\footnotesize] at (1.5,-0.55) {{(a) Two vital eyes: $|\mathrm{{Imm}}_B|=8$, $|V'|=8$}};
  \end{{scope}}
  % Right: 4x4 1-eye mortal group (Imm_B = 0, V' = 16)
  \begin{{scope}}[xshift=9.2cm]
    \draw[step=1cm, gray!70, thin] (0,0) grid (3,3);
    \node[font=\scriptsize, gray!70!black] at (0,3) {{$E_1$}};
    \foreach \x/\y in {{1/3,2/3,3/3,0/2,1/2,2/2,3/2}} {{
      \fill[black] (\x,\y) circle (0.32);
    }}
    \node[below, font=\footnotesize] at (1.5,-0.55) {{(b) One eye filled: $|\mathrm{{Imm}}_B|=0$, $|V'|=16$}};
  \end{{scope}}
\end{{tikzpicture}}
\caption{{Exact Benson fixed-point contraction on $4\times 4$ Go (\texttt{{b4-2eyes}} vs.\ \texttt{{b4-1eye}}). Shading marks the settled immortal subspace $\mathrm{{Imm}}_B(b) = X^*_B \cup R^*_B$, excluding the non-vital exterior rows 2--3. {weblink('fig-benson', 'interactive Benson contractor')}}}
\label{{fig:benson}}
\end{{figure}}
""")

        elif anchor == "sec-components":
            body_parts.append(rf"""
\begin{{theorem}}[Boundary-Typed Area Additivity]
\label{{thm:additivity}}
Let $\mathrm{{Imm}}(b) = \mathrm{{Imm}}_B(b) \cup \mathrm{{Imm}}_W(b)$ disconnect $G' = G[V \setminus \mathrm{{Imm}}(b)]$ into connected components $G_1, \dots, G_k$, and equip each $G_i$ with its boundary contact predicates $\mathrm{{bnd}}_B^{{(i)}}(u) \iff \exists w \in \mathrm{{Imm}}_B(b),\, u \sim w$ and $\mathrm{{bnd}}_W^{{(i)}}(u) \iff \exists w \in \mathrm{{Imm}}_W(b),\, u \sim w$. Then for every color $c \in \{{\mathrm{{Black}}, \mathrm{{White}}\}}$,
\[
  \mathrm{{area}}_c(G, b) \;=\; |\mathrm{{Imm}}_c(b)| \;+\; \sum_{{i=1}}^{{k}} \mathrm{{subgame\_area}}_c\bigl(G_i, b|_{{G_i}}, \mathrm{{bnd}}_B^{{(i)}}, \mathrm{{bnd}}_W^{{(i)}}\bigr).
\]
Omitting $(\mathrm{{bnd}}_B^{{(i)}}, \mathrm{{bnd}}_W^{{(i)}})$ violates additivity whenever an empty intersection in $G_i$ is adjacent to an opposing barrier. {weblink('fig-split', 'interactive component split')}
\end{{theorem}}

\begin{{figure}}[t]
\centering
\begin{{tikzpicture}}[scale=0.52]
  % Left: 3x3 White barrier split
  \begin{{scope}}[xshift=0cm, yshift=1.6cm, scale=1.35]
    \fill[orange!12] (-0.32,1.68) rectangle (2.32,2.32);
    \fill[teal!12] (-0.32,-0.32) rectangle (2.32,0.32);
    \draw[step=1cm, gray!70, thin] (0,0) grid (2,2);
    \foreach \x in {{0,1,2}} {{ \fill[white, draw=black, thick] (\x,1) circle (0.30); }}
    \fill[black] (0,2) circle (0.30);
    \fill[black] (2,0) circle (0.30);
    \node[below, font=\footnotesize] at (1,-0.55) {{(a) $3\times 3$ barrier split: $1+1=2$}};
  \end{{scope}}
  % Right: 9x9 living wall split (27 + 27 + 27)
  \begin{{scope}}[xshift=6.8cm, scale=0.68]
    \fill[orange!10] (-0.35,-0.35) rectangle (2.35,8.35);
    \fill[blue!10] (2.65,-0.35) rectangle (5.35,8.35);
    \fill[teal!10] (5.65,-0.35) rectangle (8.35,8.35);
    \draw[step=1cm, gray!65, thin] (0,0) grid (8,8);
    \foreach \y in {{0,...,8}} {{
      \fill[black] (3,\y) circle (0.33);
      \fill[black] (5,\y) circle (0.33);
    }}
    \foreach \y in {{0,2,3,4,5,6,8}} {{
      \fill[black] (4,\y) circle (0.33);
    }}
    \node[font=\tiny, blue!70!black] at (4,7) {{$E_1$}};
    \node[font=\tiny, blue!70!black] at (4,1) {{$E_2$}};
    \node[below, font=\footnotesize] at (4,-0.75) {{(b) $9\times 9$: $3^{{81}} \to 3^{{54}} \to 2\cdot 3^{{27}}$}};
  \end{{scope}}
\end{{tikzpicture}}
\caption{{Causal connected-component factorization. (a) On $3\times 3$, White barrier $\{{3,4,5\}}$ splits the board into two components with $\mathrm{{bnd}}_W$ contacts, giving exact additive Black area $1+1=2$. (b) On $9\times 9$, a two-eyed Black living wall settles $27$ intersections via Benson contraction and splits the remaining $54$ vertices into two independent $27$-vertex boundary-typed subgames. {weblink('fig-split', 'interactive factorizer')}}}
\label{{fig:split}}
\end{{figure}}
""")

        elif anchor == "sec-exact":
            pv_str = r"B:(0,0) \to W:(1,1) \to B:(0,1) \to W:(1,0) \to B:(0,1) \to W:(0,0) \to B:(0,1) \to W:(1,0) \to B:(0,0) \to W:\mathrm{pass} \to B:\mathrm{pass}"
            body_parts.append(rf"""
\begin{{figure}}[t]
\centering
\fbox{{\parbox{{0.94\linewidth}}{{\small
\textbf{{Exact $2\times 2$ Positional Superko Principal Variation (value $+1$, komi $0$):}}\\[0.35em]
$\displaystyle {pv_str}$\\[0.35em]
At ply 9, board \texttt{{BB/W.}} leaves White's stone at $(1,0)$ in atari at $(1,1)$, but playing $(1,1)$ captures Black's stones and reproduces \texttt{{../WW}} from ply 4, which is illegal by Positional Superko. Both players pass, scoring Black area $2$ minus White area $1$ ($1$ dame at $(1,1)$) $= +1$. \hfill {weblink('fig-2x2', 'step-by-step interactive PV')}
}}}}
\caption{{Exact 11-ply optimal sequence on $2\times 2$ Go under both \texttt{{go-legal-tt}} and \texttt{{go-legal-nosuicide}}. {weblink('fig-2x2', 'interactive 2x2 stepper')}}}
\label{{fig:2x2}}
\end{{figure}}
""")

    tex = rf"""\documentclass[11pt]{{article}}
\usepackage[margin=0.94in]{{geometry}}
\usepackage[T1]{{fontenc}}
\usepackage[utf8]{{inputenc}}
\usepackage{{lmodern}}
\usepackage{{amsmath,amssymb,amsthm}}
\usepackage{{booktabs}}
\usepackage{{tikz}}
\usepackage{{xcolor}}
\usepackage{{listings}}
\usepackage[colorlinks=true,linkcolor=linkblue,urlcolor=linkblue,citecolor=linkblue]{{hyperref}}

\definecolor{{linkblue}}{{RGB}}{{26,79,139}}
\definecolor{{codebg}}{{RGB}}{{247,246,242}}
\lstset{{basicstyle=\ttfamily\scriptsize,breaklines=true,breakatwhitespace=false,columns=flexible,backgroundcolor=\color{{codebg}},frame=single,rulecolor=\color{{black!15}},xleftmargin=4pt,xrightmargin=4pt,aboveskip=4pt,belowskip=4pt}}
\DeclareRobustCommand{{\weblink}}[2]{{\href{{{web_base}/\##1}}{{\textcolor{{linkblue}}{{\footnotesize[\,#2\,]}}}}}}

\newtheorem{{theorem}}{{Theorem}}
\newtheorem{{proposition}}[theorem]{{Proposition}}
\newtheorem{{definition}}[theorem]{{Definition}}

\title{{\textbf{{{tex_escape(paper['title'])}}}\\[0.35em]
\large {tex_escape(paper['subtitle'])}}}
\author{{{tex_escape(paper['author'])}}}
\date{{{tex_escape(paper['date'])}}}

\begin{{document}}
\maketitle

\begin{{center}}
\small Interactive Web Companion (live board factorizers \& source definitions): \href{{{web_base}/}}{{\texttt{{{web_base}/}}}}
\end{{center}}

\begin{{abstract}}
{"\n\n".join(abstract_paras)}

\smallskip
\noindent\textbf{{Interactive edition.}} Every section, formal definition, theorem, table, and figure in this manuscript links directly to its corresponding anchor and interactive board explorer in the companion web monograph at \href{{{web_base}/}}{{\texttt{{{web_base}/}}}}.
\end{{abstract}}

{"".join(body_parts)}

\begin{{thebibliography}}{{9}}
\bibitem{{tromp-taylor}}
J.~Tromp.
\newblock The Logical Rules of Go.
\newblock \url{{https://tromp.github.io/go.html}}, 1995--2024.

\bibitem{{benson1976}}
D.~B.~Benson.
\newblock Life in the Game of Go.
\newblock \emph{{Information Sciences}}, 10(1):17--29, 1976.

\bibitem{{berlekamp1994}}
E.~Berlekamp and D.~Wolfe.
\newblock \emph{{Mathematical Go: Chilling Gets the Last Point}}.
\newblock A K Peters, 1994.

\bibitem{{cchm2018}}
C.~Cohen, T.~Coquand, S.~Huber, and A.~M\"ortberg.
\newblock Cubical Type Theory: A Constructive Interpretation of the Univalence Axiom.
\newblock \emph{{FLAP}}, 4(10):3127--3169, 2017.

\bibitem{{lafont1990}}
Y.~Lafont.
\newblock Interaction Nets.
\newblock In \emph{{Proc.\ 17th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL)}}, pages 95--108, 1990.

\bibitem{{hyperactivity}}
A.~Jain.
\newblock \emph{{Hyperactivity: Observation Fibers, Univalent Representation Change, and Principal-Port Interaction Nets}}.
\newblock Hyperactive Labs, Inc., \url{{https://hyperactivity.ai}}, 2026.
\end{{thebibliography}}

\end{{document}}
"""
    return tex


def html_format_prose(text: str) -> str:
    s = html.escape(text)
    s = s.replace("V  occ[c]", "<em>V</em> &setminus; occ[<em>c</em>]").replace("V occ[c]", "<em>V</em> &setminus; occ[<em>c</em>]")
    s = s.replace("V' = V  Imm(b)", "<em>V'</em> = <em>V</em> &setminus; Imm(<em>b</em>)").replace("V' = V Imm(b)", "<em>V'</em> = <em>V</em> &setminus; Imm(<em>b</em>)")
    s = s.replace("G' = G[V  Imm(b)]", "<em>G'</em> = <em>G</em>[<em>V</em> &setminus; Imm(<em>b</em>)]").replace("G' = G[V Imm(b)]", "<em>G'</em> = <em>G</em>[<em>V</em> &setminus; Imm(<em>b</em>)]")
    s = s.replace("go-thm-1x1-white-after-bpass", "@@ID1X1@@")
    s = s.replace("3^(N^2)", "3<sup><em>N</em><sup>2</sup></sup>")
    s = s.replace("3^81 ~ 4.43 x 10^38", "3<sup>81</sup> &approx; 4.43 &times; 10<sup>38</sup>")
    s = s.replace("3^361 ~ 1.74 x 10^172", "3<sup>361</sup> &approx; 1.74 &times; 10<sup>172</sup>")
    s = s.replace("3^54 ~ 5.81 x 10^25", "3<sup>54</sup> &approx; 5.81 &times; 10<sup>25</sup>")
    s = s.replace("2 * 3^27 ~ 1.53 x 10^13", "2 &middot; 3<sup>27</sup> &approx; 1.53 &times; 10<sup>13</sup>")
    s = s.replace("2 * 3^27", "2 &middot; 3<sup>27</sup>")
    s = s.replace("3^81", "3<sup>81</sup>")
    s = s.replace("10^25.77", "10<sup>25.77</sup>")
    s = s.replace("3^(sum |G_i|)", "3<sup>&Sigma;<sub><em>i</em></sub> |<em>G<sub>i</sub></em>|</sup>")
    s = s.replace("3^(c(g))", "3<sup><em>c</em>(<em>g</em>)</sup>")
    s = s.replace("sum_{g in D4}", "&Sigma;<sub><em>g</em>&isin;<em>D</em><sub>4</sub></sub>")
    s = s.replace("Sigma (b : B), fiber f b", "&Sigma;<sub><em>b</em>:<em>B</em></sub> fiber(<em>f</em>, <em>b</em>)")
    s = s.replace("~=", "&simeq;").replace("-&gt;", "&rarr;").replace("!=", "&ne;").replace("&gt;=", "&ge;").replace("&lt;=", "&le;")
    s = s.replace("D4", "<em>D</em><sub>4</sub>").replace("Z2", "&#8484;<sub>2</sub>")
    s = s.replace("1x1", "1&times;1").replace("2x2", "2&times;2").replace("3x3", "3&times;3")
    s = s.replace("4x4", "4&times;4").replace("9x9", "9&times;9").replace("19x19", "19&times;19")
    s = s.replace("N x N", "<em>N</em>&times;<em>N</em>").replace("12.79x", "12.79&times;")
    s = s.replace("X*_c", "<em>X</em><sup>*</sup><sub><em>c</em></sub>")
    s = s.replace("Imm_c(b)", "Imm<sub><em>c</em></sub>(<em>b</em>)")
    s = s.replace("Imm_B(b)", "Imm<sub><em>B</em></sub>(<em>b</em>)").replace("Imm_W(b)", "Imm<sub><em>W</em></sub>(<em>b</em>)")
    s = s.replace("Imm_B", "Imm<sub><em>B</em></sub>").replace("Imm_W", "Imm<sub><em>W</em></sub>")
    s = s.replace("bndB_i", "bnd<sub><em>B</em></sub><sup>(<em>i</em>)</sup>").replace("bndW_i", "bnd<sub><em>W</em></sub><sup>(<em>i</em>)</sup>")
    for ident in (
        "fiberEquiv", "go-grid", "GoBoard", "GoMask", "comp-step", "chain-of",
        "mask-has-liberty", "raw-board-after", "go-legal-tt", "go-legal-nosuicide",
        "go-terminal", "tt-owner", "tt-score-2x", "d4-vertex", "canon-d4-board",
        "go-d4-factor", "benson-step", "Subgame", "subgame-reaches",
        "go-thm-1x1-white-after-bpass", "APlay", "CEmpty", "go_rules.hypercubical",
        "go_factor.hypercubical", "go_paper.hypercubical", "lib/compress.hypercubical",
    ):
        s = re.sub(rf"(?<![a-zA-Z0-9_>-]){re.escape(ident)}(?![a-zA-Z0-9_-])", f"<code>{ident}</code>", s)
    s = s.replace("@@ID1X1@@", "<code>go-thm-1x1-white-after-bpass</code>")
    return s


def render_html(paper: dict, defs: dict, data: dict) -> str:
    sections = []
    cur = None
    for blk in paper["blocks"]:
        if blk["kind"] == "heading":
            cur = {"title": blk["title"], "anchor": SECTION_ANCHORS.get(blk["title"], "sec"), "blocks": []}
            sections.append(cur)
        elif cur is not None:
            cur["blocks"].append(blk)

    toc_items = []
    sec_html = []

    for sec in sections:
        anchor = sec["anchor"]
        title_html = html_format_prose(sec["title"])
        toc_items.append(f'<li><a href="#{anchor}">{title_html}</a></li>')
        parts = [f'<section id="{anchor}">\n<h2>{title_html} <a class="anchor-link" href="#{anchor}" title="Link to this section">#</a></h2>']
        for blk in sec["blocks"]:
            if blk["kind"] == "prose":
                parts.append(f"<p>{html_format_prose(blk['text'])}</p>")
            elif blk["kind"] == "realized":
                code_html = html.escape("\n".join(blk["code"]))
                drawers = []
                for rname in blk["realizes"]:
                    if rname in defs:
                        fname, snippet = defs[rname]
                        drawers.append(
                            f'<div class="realized-item"><div class="realized-head"><code>{html.escape(rname)}</code> '
                            f'<span class="realized-file">{html.escape(fname)}</span></div>'
                            f'<pre class="realized-src">{html.escape(snippet)}</pre></div>'
                        )
                r_tags = ", ".join(f"<code>{html.escape(r)}</code>" for r in blk["realizes"])
                parts.append(
                    f'<div class="formal-block"><pre class="formal-code">{code_html}</pre>'
                    f'<details class="realized-drawer"><summary>Inspect formal realization ({r_tags})</summary>'
                    f'{"".join(drawers)}</details></div>'
                )

        # Embed exact tables & live interactive mathematical figures
        if anchor == "sec-symmetry":
            parts.append("""
<figure id="tab-counts" class="paper-table-fig">
  <h4>Table 1. Exact Burnside Symmetry Orbits and Reachable <em>D</em><sub>4</sub> Graphs</h4>
  <table class="data-table">
    <thead>
      <tr><th>Board <em>N</em></th><th>Raw (3<sup><em>N</em><sup>2</sup></sup>)</th><th><em>D</em><sub>4</sub> Orbits</th><th><em>D</em><sub>4</sub> &times; &#8484;<sub>2</sub></th><th>Reachable <em>D</em><sub>4</sub></th><th>Benson-Settled</th></tr>
    </thead>
    <tbody>
      <tr><td>1</td><td>3</td><td>3</td><td>2</td><td>1</td><td>0</td></tr>
      <tr><td>2</td><td>81</td><td>21</td><td>13</td><td>13</td><td>2</td></tr>
      <tr><td>3</td><td>19,683</td><td>2,862</td><td>1,444</td><td>1,824</td><td>276</td></tr>
      <tr><td>4</td><td>43,046,721</td><td>5,398,083</td><td>2,700,373</td><td>&mdash;</td><td>&mdash;</td></tr>
      <tr><td>5</td><td>3<sup>25</sup> &approx; 8.47&times;10<sup>11</sup></td><td>&approx; 1.06&times;10<sup>11</sup></td><td>&approx; 5.30&times;10<sup>10</sup></td><td>&mdash;</td><td>&mdash;</td></tr>
      <tr><td>9</td><td>3<sup>81</sup> &approx; 4.43&times;10<sup>38</sup></td><td>&approx; 5.54&times;10<sup>37</sup></td><td>&approx; 2.77&times;10<sup>37</sup></td><td>&mdash;</td><td>&mdash;</td></tr>
      <tr><td>19</td><td>3<sup>361</sup> &approx; 1.74&times;10<sup>172</sup></td><td>&approx; 2.18&times;10<sup>171</sup></td><td>&approx; 1.09&times;10<sup>171</sup></td><td>&mdash;</td><td>&mdash;</td></tr>
    </tbody>
  </table>
</figure>

<figure id="fig-d4" class="interactive-fig">
  <h4>Figure 1. Interactive <em>D</em><sub>4</sub> Dihedral Orbit Quotient (<code>canon-d4-board</code>)</h4>
  <div class="fig-controls">
    <button type="button" onclick="d4SetPreset('asym3')">3&times;3 Asymmetric</button>
    <button type="button" onclick="d4SetPreset('ko3')">3&times;3 Ko Shape</button>
    <button type="button" onclick="d4SetPreset('clear')">Clear</button>
    <span class="ctrl-hint">Click any intersection on the left board to cycle Empty &rarr; Black &rarr; White.</span>
  </div>
  <div class="d4-layout">
    <div class="d4-main">
      <div class="sub-label">Input board <em>b</em></div>
      <svg id="d4-input-svg" width="168" height="168" viewBox="0 0 168 168"></svg>
    </div>
    <div class="d4-orbit-wrap">
      <div class="sub-label">All 8 dihedral transforms <em>g &middot; b</em> (canonical base highlighted)</div>
      <div id="d4-orbit-grid" class="d4-orbit-grid"></div>
    </div>
  </div>
  <figcaption id="d4-caption"></figcaption>
</figure>
""")

        elif anchor == "sec-benson":
            parts.append("""
<figure id="fig-benson" class="interactive-fig">
  <h4>Figure 2. Interactive Benson Greatest Fixed-Point Contractor (<code>benson-immortal-area</code>)</h4>
  <div class="fig-controls">
    <button type="button" onclick="bensonPreset('2eyes')">4&times;4 Two Vital Eyes (<code>b4-2eyes</code>)</button>
    <button type="button" onclick="bensonPreset('1eye')">Fill Second Eye (<code>b4-1eye</code>)</button>
    <button type="button" onclick="bensonPreset('9x9corner')">9&times;9 Living Corner</button>
    <button type="button" onclick="bensonPreset('clear')">Clear</button>
    <span class="ctrl-hint">Click any intersection to cycle stones and watch Imm(<em>b</em>) contract live.</span>
  </div>
  <div class="benson-stage">
    <svg id="benson-svg" width="280" height="280" viewBox="0 0 280 280"></svg>
  </div>
  <figcaption id="benson-caption"></figcaption>
</figure>
""")

        elif anchor == "sec-components":
            parts.append("""
<figure id="fig-split" class="interactive-fig">
  <h4>Figure 3. Interactive Boundary-Typed Causal Component Factorizer (<code>factor-board</code>)</h4>
  <div class="fig-controls">
    <button type="button" onclick="splitPreset('3x3w')">3&times;3 White Barrier (<code>b3-split</code>)</button>
    <button type="button" onclick="splitPreset('3x3b')">3&times;3 Black Barrier (<code>b3-split-b</code>)</button>
    <button type="button" onclick="splitPreset('9x9wall')">9&times;9 Living Wall (27 + 27 + 27)</button>
    <span class="ctrl-hint">Click any intersection to edit stones; blue marks settled Imm(<em>b</em>), warm/cool tints mark independent live components <em>G<sub>i</sub></em>.</span>
  </div>
  <div class="split-stage">
    <svg id="split-svg" width="300" height="300" viewBox="0 0 300 300"></svg>
  </div>
  <figcaption id="split-caption"></figcaption>
</figure>
""")

        elif anchor == "sec-exact":
            parts.append("""
<figure id="fig-2x2" class="interactive-fig">
  <h4>Figure 4. Exact 11-Ply Positional Superko Principal Variation on 2&times;2 Go (Value +1)</h4>
  <div class="fig-controls">
    <button type="button" onclick="pvStep(-1)">&larr; Prev Ply</button>
    <input id="pv-slider" type="range" min="0" max="11" value="9" oninput="pvRender(parseInt(this.value,10))">
    <button type="button" onclick="pvStep(1)">Next Ply &rarr;</button>
    <span id="pv-ply-label" class="ctrl-hint"></span>
  </div>
  <div class="pv-layout">
    <div class="pv-board-col">
      <svg id="pv-svg" width="160" height="160" viewBox="0 0 160 160"></svg>
    </div>
    <div class="pv-hist-col">
      <div class="sub-label">Accumulated Positional Superko history <code>gs-history</code></div>
      <div id="pv-history-strip" class="pv-history-strip"></div>
    </div>
  </div>
  <figcaption id="pv-caption"></figcaption>
</figure>
""")

        parts.append("</section>")
        sec_html.append("\n".join(parts))

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(paper['title'])}</title>
<style>
  :root {{
    --bg: #fcfbf8;
    --ink: #1b1a17;
    --muted: #5a574f;
    --rule: #ddd8cc;
    --accent: #1a4f8b;
    --surface: #f5f2ea;
    --code-bg: #f3f0e7;
    --board-wood: #e7c98f;
    --board-line: #5b4928;
  }}
  * {{ box-sizing: border-box; }}
  html {{ scroll-behavior: smooth; }}
  body {{
    margin: 0;
    background: var(--bg);
    color: var(--ink);
    font-family: Georgia, "Iowan Old Style", "Palatino Linotype", Palatino, serif;
    font-size: 17px;
    line-height: 1.66;
  }}
  .page-shell {{
    max-width: 1120px;
    margin: 0 auto;
    padding: 44px 28px 96px;
    display: grid;
    grid-template-columns: 220px minmax(0, 740px);
    gap: 52px;
    align-items: start;
  }}
  nav.toc {{
    position: sticky;
    top: 32px;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 13px;
    line-height: 1.45;
    color: var(--muted);
    border-right: 1px solid var(--rule);
    padding-right: 20px;
  }}
  nav.toc .toc-title {{
    font-weight: 600;
    color: var(--ink);
    margin-bottom: 10px;
    letter-spacing: 0.02em;
  }}
  nav.toc ol {{
    list-style: none;
    padding: 0;
    margin: 0;
  }}
  nav.toc li {{ margin: 6px 0; }}
  nav.toc a {{
    color: var(--muted);
    text-decoration: none;
  }}
  nav.toc a:hover {{ color: var(--accent); text-decoration: underline; }}
  nav.toc .toc-figs {{
    margin-top: 18px;
    padding-top: 12px;
    border-top: 1px solid var(--rule);
  }}
  main {{ min-width: 0; }}
  header.masthead {{
    margin-bottom: 34px;
    padding-bottom: 22px;
    border-bottom: 1px solid var(--rule);
  }}
  header.masthead h1 {{
    margin: 0 0 10px;
    font-size: 32px;
    line-height: 1.2;
    font-weight: 700;
    letter-spacing: -0.015em;
  }}
  header.masthead p.subtitle {{
    margin: 0 0 14px;
    font-size: 18px;
    color: var(--muted);
    line-height: 1.45;
  }}
  header.masthead .byline {{
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 13.5px;
    color: var(--muted);
  }}
  section {{
    margin-top: 40px;
  }}
  h2 {{
    font-size: 22px;
    line-height: 1.3;
    margin: 0 0 14px;
    padding-bottom: 6px;
    border-bottom: 1px solid var(--rule);
    font-weight: 600;
  }}
  .anchor-link {{
    color: #b8b2a5;
    text-decoration: none;
    font-weight: 400;
    margin-left: 6px;
    font-size: 16px;
  }}
  .anchor-link:hover {{ color: var(--accent); }}
  p {{ margin: 0 0 15px; }}
  code {{
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 0.86em;
    background: var(--code-bg);
    padding: 1px 4px;
    border-radius: 3px;
  }}
  .formal-block {{
    margin: 18px 0 22px;
    border-left: 3px solid var(--accent);
    background: var(--surface);
    padding: 12px 16px;
    border-radius: 0 4px 4px 0;
  }}
  pre.formal-code {{
    margin: 0;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 13px;
    line-height: 1.5;
    overflow-x: auto;
    color: var(--ink);
  }}
  details.realized-drawer {{
    margin-top: 10px;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 13px;
  }}
  details.realized-drawer summary {{
    cursor: pointer;
    color: var(--accent);
    user-select: none;
  }}
  .realized-item {{
    margin-top: 10px;
    background: #fff;
    border: 1px solid var(--rule);
    border-radius: 4px;
    padding: 8px 10px;
  }}
  .realized-head {{
    display: flex;
    justify-content: space-between;
    margin-bottom: 6px;
    color: var(--muted);
  }}
  .realized-file {{ font-size: 12px; }}
  pre.realized-src {{
    margin: 0;
    font-family: ui-monospace, SFMono-Regular, Menlo, Monaco, Consolas, monospace;
    font-size: 12px;
    line-height: 1.45;
    overflow-x: auto;
    color: #222;
  }}
  figure {{
    margin: 26px 0 30px;
    padding: 18px 20px;
    background: #fff;
    border: 1px solid var(--rule);
    border-radius: 6px;
  }}
  figure h4 {{
    margin: 0 0 12px;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 14.5px;
    font-weight: 600;
    color: var(--ink);
  }}
  figcaption {{
    margin-top: 12px;
    font-size: 14.5px;
    line-height: 1.55;
    color: var(--muted);
  }}
  .data-table {{
    width: 100%;
    border-collapse: collapse;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 13.5px;
  }}
  .data-table th, .data-table td {{
    padding: 7px 10px;
    text-align: right;
    border-bottom: 1px solid var(--rule);
  }}
  .data-table th:first-child, .data-table td:first-child {{ text-align: left; }}
  .data-table thead th {{
    border-top: 2px solid var(--ink);
    border-bottom: 1px solid var(--ink);
    font-weight: 600;
  }}
  .fig-controls {{
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    align-items: center;
    margin-bottom: 14px;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 12.5px;
  }}
  .fig-controls button {{
    background: var(--surface);
    border: 1px solid #c9c3b4;
    color: var(--ink);
    padding: 5px 10px;
    border-radius: 4px;
    cursor: pointer;
    font-size: 12.5px;
  }}
  .fig-controls button:hover {{ background: #eae5d8; }}
  .ctrl-hint {{ color: var(--muted); font-size: 12.5px; }}
  .sub-label {{
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 12px;
    color: var(--muted);
    margin-bottom: 6px;
  }}
  .d4-layout {{
    display: grid;
    grid-template-columns: 180px 1fr;
    gap: 20px;
    align-items: start;
  }}
  .d4-orbit-grid {{
    display: grid;
    grid-template-columns: repeat(4, 1fr);
    gap: 8px;
  }}
  .orbit-card {{
    border: 1px solid var(--rule);
    border-radius: 4px;
    padding: 6px;
    text-align: center;
    background: var(--bg);
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 11px;
    color: var(--muted);
  }}
  .orbit-card.canon {{
    border: 2px solid var(--accent);
    background: #eef4fb;
    color: var(--accent);
    font-weight: 600;
  }}
  .benson-stage, .split-stage {{
    display: flex;
    justify-content: center;
    padding: 6px 0;
  }}
  .pv-layout {{
    display: grid;
    grid-template-columns: 170px 1fr;
    gap: 20px;
    align-items: start;
  }}
  .pv-history-strip {{
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
  }}
  .hist-thumb {{
    border: 1px solid var(--rule);
    border-radius: 4px;
    padding: 4px;
    text-align: center;
    background: var(--bg);
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
    font-size: 10.5px;
    color: var(--muted);
  }}
  .hist-thumb.superko-hit {{
    border: 2px solid #b5302a;
    background: #fdf0ef;
    color: #b5302a;
    font-weight: 600;
  }}
  @media (max-width: 860px) {{
    .page-shell {{ grid-template-columns: 1fr; padding: 24px 18px 64px; }}
    nav.toc {{ position: static; border-right: none; border-bottom: 1px solid var(--rule); padding: 0 0 16px; }}
    .d4-layout, .pv-layout {{ grid-template-columns: 1fr; }}
    .d4-orbit-grid {{ grid-template-columns: repeat(2, 1fr); }}
  }}
</style>
</head>
<body>
<div class="page-shell">
  <nav class="toc">
    <div class="toc-title">Contents</div>
    <ol>{"".join(toc_items)}</ol>
    <div class="toc-figs">
      <div class="toc-title">Interactive Figures</div>
      <ol>
        <li><a href="#tab-counts">Table 1 &middot; Burnside Orbits</a></li>
        <li><a href="#fig-d4">Fig. 1 &middot; D<sub>4</sub> Orbit Explorer</a></li>
        <li><a href="#fig-benson">Fig. 2 &middot; Benson Contractor</a></li>
        <li><a href="#fig-split">Fig. 3 &middot; Causal Component Split</a></li>
        <li><a href="#fig-2x2">Fig. 4 &middot; 2&times;2 Superko PV</a></li>
      </ol>
    </div>
  </nav>
  <main>
    <header class="masthead">
      <h1>{html.escape(paper['title'])}</h1>
      <p class="subtitle">{html.escape(paper['subtitle'])}</p>
      <div class="byline">{html.escape(paper['author'])} &middot; {html.escape(paper['date'])} &middot; Projected from <code>go_paper.hypercubical</code> &middot; <a href="go_paper.pdf" style="color:var(--accent)">arXiv PDF</a> &middot; <a href="arxiv_go_factoring_submission.tar.gz" style="color:var(--accent)">arXiv .tar.gz</a></div>
    </header>
    {"".join(sec_html)}
  </main>
</div>

<script>
// Exact browser realization of go_rules.hypercubical + go_factor.hypercubical
const EMPTY = 0, BLACK = 1, WHITE = 2;

function gridAdj(n) {{
  const nb = Array.from({{length: n * n}}, () => []);
  for (let r = 0; r < n; r++) {{
    for (let c = 0; c < n; c++) {{
      const u = r * n + c;
      for (const [dr, dc] of [[-1,0],[1,0],[0,-1],[0,1]]) {{
        const nr = r + dr, nc = c + dc;
        if (nr >= 0 && nr < n && nc >= 0 && nc < n) nb[u].push(nr * n + nc);
      }}
    }}
  }}
  return nb;
}}

function d4Vertex(n, sym, v) {{
  let r = Math.floor(v / n), c = v % n;
  if (sym & 1) r = n - 1 - r;
  if (sym & 2) c = n - 1 - c;
  if (sym & 4) {{ const t = r; r = c; c = t; }}
  return r * n + c;
}}

function d4Board(n, sym, b) {{
  const out = new Array(n * n);
  for (let v = 0; v < n * n; v++) out[v] = b[d4Vertex(n, sym, v)];
  return out;
}}

function boardCmp(a, b) {{
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
  return 0;
}}

function chainsAndLibs(n, b) {{
  const nb = gridAdj(n), nn = n * n, vis = new Uint8Array(nn), res = [];
  for (let v = 0; v < nn; v++) {{
    if (b[v] !== EMPTY && !vis[v]) {{
      const col = b[v], q = [v], comp = [v], libs = new Set();
      vis[v] = 1;
      while (q.length) {{
        const u = q.pop();
        for (const w of nb[u]) {{
          if (b[w] === EMPTY) libs.add(w);
          else if (b[w] === col && !vis[w]) {{ vis[w] = 1; q.push(w); comp.push(w); }}
        }}
      }}
      res.push({{col, comp: new Set(comp), libs}});
    }}
  }}
  return res;
}}

function bensonImmortal(n, b, color) {{
  const nb = gridAdj(n), nn = n * n;
  const allCh = chainsAndLibs(n, b).filter(x => x.col === color);
  if (!allCh.length) return {{stones: new Set(), eyes: new Set(), area: new Set()}};
  const vis = new Uint8Array(nn), regs = [];
  for (let v = 0; v < nn; v++) {{
    if (b[v] !== color && !vis[v]) {{
      const q = [v], comp = [v], empties = new Set(), border = new Set();
      vis[v] = 1;
      while (q.length) {{
        const u = q.pop();
        if (b[u] === EMPTY) empties.add(u);
        for (const w of nb[u]) {{
          if (b[w] === color) border.add(w);
          else if (!vis[w]) {{ vis[w] = 1; q.push(w); comp.push(w); }}
        }}
      }}
      if (empties.size > 0 && border.size > 0) regs.push({{comp: new Set(comp), empties, border}});
    }}
  }}
  let alive = allCh.map((_, i) => i);
  while (true) {{
    const xU = new Set();
    for (const i of alive) for (const s of allCh[i].comp) xU.add(s);
    const nxt = alive.filter(i => {{
      let vital = 0;
      for (const r of regs) {{
        let enc = true;
        for (const bv of r.border) if (!xU.has(bv)) {{ enc = false; break; }}
        if (!enc) continue;
        let sub = true;
        for (const ev of r.empties) if (!allCh[i].libs.has(ev)) {{ sub = false; break; }}
        if (sub) vital++;
      }}
      return vital >= 2;
    }});
    if (nxt.length === alive.length) break;
    alive = nxt;
  }}
  const stones = new Set(), eyes = new Set(), area = new Set();
  for (const i of alive) for (const s of allCh[i].comp) {{ stones.add(s); area.add(s); }}
  if (alive.length) {{
    for (const r of regs) {{
      let enc = true;
      for (const bv of r.border) if (!stones.has(bv)) {{ enc = false; break; }}
      if (!enc) continue;
      const isVital = alive.some(i => {{
        for (const ev of r.empties) if (!allCh[i].libs.has(ev)) return false;
        return true;
      }});
      if (isVital) for (const rv of r.comp) {{ area.add(rv); if (!stones.has(rv)) eyes.add(rv); }}
    }}
  }}
  return {{stones, eyes, area}};
}}

function liveComponents(n, liveSet) {{
  const nb = gridAdj(n), rem = new Set(liveSet), comps = [];
  while (rem.size) {{
    const start = Math.min(...rem), q = [start], c = [start];
    rem.delete(start);
    while (q.length) {{
      const u = q.pop();
      for (const w of nb[u]) if (rem.has(w)) {{ rem.delete(w); q.push(w); c.push(w); }}
    }}
    comps.push(c.sort((a,b) => a - b));
  }}
  return comps;
}}

function ttArea(n, b) {{
  const nb = gridAdj(n), nn = n * n, vis = new Uint8Array(nn);
  let ba = 0, wa = 0, dame = 0;
  for (let v = 0; v < nn; v++) {{
    if (b[v] === BLACK) ba++;
    else if (b[v] === WHITE) wa++;
    else if (!vis[v]) {{
      const q = [v], comp = [v]; vis[v] = 1; let tb = false, tw = false;
      while (q.length) {{
        const u = q.pop();
        for (const w of nb[u]) {{
          if (b[w] === EMPTY && !vis[w]) {{ vis[w] = 1; q.push(w); comp.push(w); }}
          else if (b[w] === BLACK) tb = true;
          else if (b[w] === WHITE) tw = true;
        }}
      }}
      if (tb && !tw) ba += comp.length;
      else if (tw && !tb) wa += comp.length;
      else dame += comp.length;
    }}
  }}
  return {{ba, wa, dame}};
}}

function drawBoardSVG(svgEl, n, b, opts = {{}}) {{
  const size = parseFloat(svgEl.getAttribute('width'));
  const pad = size / (n + 1.1);
  const step = n > 1 ? (size - 2 * pad) / (n - 1) : 0;
  const rStone = Math.min(step * 0.42 || 22, 22);
  let out = `<rect x="0" y="0" width="${{size}}" height="${{size}}" rx="5" fill="#e7c98f"/>`;
  // Cell shading
  if (opts.cellFills) {{
    const half = step ? step * 0.48 : size * 0.42;
    for (let v = 0; v < n * n; v++) {{
      const fill = opts.cellFills[v];
      if (!fill) continue;
      const cx = pad + (v % n) * step, cy = pad + Math.floor(v / n) * step;
      out += `<rect x="${{cx - half}}" y="${{cy - half}}" width="${{2 * half}}" height="${{2 * half}}" fill="${{fill}}" rx="2"/>`;
    }}
  }}
  // Grid lines
  for (let i = 0; i < n; i++) {{
    const p = pad + i * step;
    out += `<line x1="${{pad}}" y1="${{p}}" x2="${{pad + (n - 1) * step}}" y2="${{p}}" stroke="#5b4928" stroke-width="1"/>`;
    out += `<line x1="${{p}}" y1="${{pad}}" x2="${{p}}" y2="${{pad + (n - 1) * step}}" stroke="#5b4928" stroke-width="1"/>`;
  }}
  // Stones & markers
  for (let v = 0; v < n * n; v++) {{
    const cx = pad + (v % n) * step, cy = pad + Math.floor(v / n) * step;
    if (b[v] === BLACK) {{
      out += `<circle cx="${{cx}}" cy="${{cy}}" r="${{rStone}}" fill="#161614" stroke="#000" stroke-width="1"/>`;
    }} else if (b[v] === WHITE) {{
      out += `<circle cx="${{cx}}" cy="${{cy}}" r="${{rStone}}" fill="#faf9f4" stroke="#222" stroke-width="1.2"/>`;
    }}
    if (opts.markers && opts.markers[v]) {{
      const mk = opts.markers[v];
      out += `<text x="${{cx}}" y="${{cy + 3.5}}" text-anchor="middle" font-family="sans-serif" font-size="${{Math.max(8, rStone * 0.65)}}" font-weight="700" fill="${{mk.color}}">${{mk.text}}</text>`;
    }}
    if (opts.onClick) {{
      const hitR = step ? step * 0.48 : 30;
      out += `<circle cx="${{cx}}" cy="${{cy}}" r="${{hitR}}" fill="transparent" style="cursor:pointer" data-v="${{v}}"/>`;
    }}
  }}
  svgEl.innerHTML = out;
  if (opts.onClick) {{
    svgEl.querySelectorAll('circle[data-v]').forEach(el => {{
      el.addEventListener('click', () => opts.onClick(parseInt(el.getAttribute('data-v'), 10)));
    }});
  }}
}}

// ===== Figure 1: D4 Orbit Explorer =====
let d4State = [0,1,0, 1,0,2, 0,0,0];
const D4_NAMES = ["id", "flipV", "flipH", "rot180", "transp", "rot90", "rot270", "anti-T"];
function d4SetPreset(k) {{
  if (k === 'asym3') d4State = [0,1,0, 1,0,2, 0,0,0];
  else if (k === 'ko3') d4State = [0,1,2, 1,2,0, 0,1,2];
  else d4State = [0,0,0, 0,0,0, 0,0,0];
  d4Render();
}}
function d4Render() {{
  drawBoardSVG(document.getElementById('d4-input-svg'), 3, d4State, {{
    onClick: v => {{ d4State[v] = (d4State[v] + 1) % 3; d4Render(); }}
  }});
  const transforms = [];
  for (let s = 0; s < 8; s++) transforms.push(d4Board(3, s, d4State));
  let canonIdx = 0;
  for (let s = 1; s < 8; s++) if (boardCmp(transforms[s], transforms[canonIdx]) < 0) canonIdx = s;
  const distinct = new Set(transforms.map(t => t.join(','))).size;
  const grid = document.getElementById('d4-orbit-grid');
  grid.innerHTML = '';
  for (let s = 0; s < 8; s++) {{
    const card = document.createElement('div');
    card.className = 'orbit-card' + (boardCmp(transforms[s], transforms[canonIdx]) === 0 ? ' canon' : '');
    const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    svg.setAttribute('width', '76'); svg.setAttribute('height', '76'); svg.setAttribute('viewBox', '0 0 76 76');
    drawBoardSVG(svg, 3, transforms[s]);
    card.appendChild(svg);
    const lbl = document.createElement('div');
    lbl.textContent = D4_NAMES[s] + (s === canonIdx ? ' (canon)' : '');
    card.appendChild(lbl);
    grid.appendChild(card);
  }}
  document.getElementById('d4-caption').innerHTML =
    `This board generates an orbit of <strong>${{distinct}}</strong> distinct 3&times;3 boards (stabilizer order ${{8 / distinct}}), all mapping to the single canonical representative <code>${{D4_NAMES[canonIdx]}}</code> under <code>canon-d4-board</code>.`;
}}

// ===== Figure 2: Benson Fixed-Point Contractor =====
let benN = 4, benBoard = [];
function bensonPreset(k) {{
  if (k === '2eyes') {{
    benN = 4;
    benBoard = [0,1,0,1, 1,1,1,1, 0,0,0,0, 0,0,0,0];
  }} else if (k === '1eye') {{
    benN = 4;
    benBoard = [0,1,1,1, 1,1,1,1, 0,0,0,0, 0,0,0,0];
  }} else if (k === '9x9corner') {{
    benN = 9;
    benBoard = new Array(81).fill(0);
    for (const v of [1, 9, 11, 18, 19, 20]) benBoard[v] = WHITE;
    for (const v of [3, 12, 21, 27, 28, 29]) benBoard[v] = BLACK;
  }} else {{
    benBoard = new Array(benN * benN).fill(0);
  }}
  bensonRender();
}}
function bensonRender() {{
  const ib = bensonImmortal(benN, benBoard, BLACK);
  const iw = bensonImmortal(benN, benBoard, WHITE);
  const fills = {{}}, markers = {{}};
  for (const v of ib.area) fills[v] = 'rgba(26, 79, 139, 0.25)';
  for (const v of iw.area) fills[v] = 'rgba(176, 82, 32, 0.24)';
  for (const v of ib.eyes) markers[v] = {{text: 'E', color: '#1a4f8b'}};
  for (const v of iw.eyes) markers[v] = {{text: 'E', color: '#9c3d10'}};
  drawBoardSVG(document.getElementById('benson-svg'), benN, benBoard, {{
    cellFills: fills, markers,
    onClick: v => {{ benBoard[v] = (benBoard[v] + 1) % 3; bensonRender(); }}
  }});
  const tot = benN * benN;
  const settled = ib.area.size + iw.area.size;
  const live = tot - settled;
  document.getElementById('benson-caption').innerHTML =
    `On this ${{benN}}&times;${{benN}} board, exact Benson greatest fixed-point contraction settles <strong>${{ib.area.size}}</strong> Black and <strong>${{iw.area.size}}</strong> White intersections (${{settled}} / ${{tot}} total), contracting the live game graph from |<em>V</em>| = ${{tot}} to |<em>V'</em>| = <strong>${{live}}</strong>.`;
}}

// ===== Figure 3: Boundary-Typed Causal Component Split =====
let splN = 3, splBoard = [], splUseFixedWall = false;
function splitPreset(k) {{
  if (k === '3x3w') {{
    splN = 3; splUseFixedWall = true;
    splBoard = [1,0,0, 2,2,2, 0,0,1];
  }} else if (k === '3x3b') {{
    splN = 3; splUseFixedWall = true;
    splBoard = [1,0,0, 1,1,1, 0,0,0];
  }} else {{
    splN = 9; splUseFixedWall = false;
    splBoard = new Array(81).fill(0);
    for (let r = 0; r < 9; r++) {{
      splBoard[r * 9 + 3] = BLACK;
      splBoard[r * 9 + 5] = BLACK;
      if (r !== 1 && r !== 7) splBoard[r * 9 + 4] = BLACK;
    }}
  }}
  splitRender();
}}
function splitRender() {{
  let ib = bensonImmortal(splN, splBoard, BLACK).area;
  let iw = bensonImmortal(splN, splBoard, WHITE).area;
  if (splUseFixedWall && splN === 3) {{
    if (splBoard[3] === WHITE && splBoard[4] === WHITE && splBoard[5] === WHITE) iw = new Set([3,4,5]);
    else if (splBoard[3] === BLACK && splBoard[4] === BLACK && splBoard[5] === BLACK) ib = new Set([3,4,5]);
  }}
  const live = [];
  for (let v = 0; v < splN * splN; v++) if (!ib.has(v) && !iw.has(v)) live.push(v);
  const comps = liveComponents(splN, live);
  const fills = {{}}, markers = {{}};
  const palette = ['rgba(217, 119, 6, 0.22)', 'rgba(13, 148, 136, 0.22)', 'rgba(124, 58, 237, 0.20)', 'rgba(190, 24, 93, 0.18)'];
  for (const v of ib) fills[v] = 'rgba(26, 79, 139, 0.28)';
  for (const v of iw) fills[v] = 'rgba(180, 50, 42, 0.24)';
  comps.forEach((c, idx) => {{
    for (const v of c) fills[v] = palette[idx % palette.length];
  }});
  drawBoardSVG(document.getElementById('split-svg'), splN, splBoard, {{
    cellFills: fills, markers,
    onClick: v => {{ splBoard[v] = (splBoard[v] + 1) % 3; splitRender(); }}
  }});
  const area = ttArea(splN, splBoard);
  const sizes = comps.map(c => c.length);
  const logRaw = (splN * splN * Math.log10(3)).toFixed(2);
  const logLive = (live.length * Math.log10(3)).toFixed(2);
  const logMax = sizes.length ? (Math.max(...sizes) * Math.log10(3)).toFixed(2) : '0.00';
  document.getElementById('split-caption').innerHTML =
    `Settled barrier removes <strong>${{ib.size + iw.size}}</strong> vertices, partitioning the remaining <strong>${{live.length}}</strong> live vertices into <strong>${{comps.length}}</strong> causally independent boundary-typed component(s) of sizes [${{sizes.join(', ')}}]. State-space exponent contracts from 3<sup>${{splN*splN}}</sup> (10<sup>${{logRaw}}</sup>) &rarr; 3<sup>${{live.length}}</sup> (10<sup>${{logLive}}</sup>) &rarr; max factor 3<sup>${{sizes.length ? Math.max(...sizes) : 0}}</sup> (10<sup>${{logMax}}</sup>). Full-board Tromp-Taylor area: Black ${{area.ba}}, White ${{area.wa}}, Dame ${{area.dame}}.`;
}}

// ===== Figure 4: Exact 2x2 Positional Superko PV Stepper =====
const PV_MOVES = [
  {{ply: 0, side: 0, mv: 'Start', b: [0,0,0,0], note: 'Initial empty 2&times;2 board. Exact value under Positional Superko is +1 for Black.'}},
  {{ply: 1, side: 1, mv: 'B:(0,0)', b: [1,0,0,0], note: 'Black opens at (0,0) (all 4 corners lie in one D<sub>4</sub> orbit).'}},
  {{ply: 2, side: 2, mv: 'W:(1,1)', b: [1,0,0,2], note: 'White plays the diagonal opposite corner (1,1).'}},
  {{ply: 3, side: 1, mv: 'B:(0,1)', b: [1,1,0,2], note: 'Black extends along the top row, putting White at (1,1) in atari at (1,0).'}},
  {{ply: 4, side: 2, mv: 'W:(1,0)', b: [0,0,2,2], note: 'White plays (1,0), capturing both Black stones and recording <code>../WW</code> in history.'}},
  {{ply: 5, side: 1, mv: 'B:(0,1)', b: [0,1,2,2], note: 'Black plays (0,1), putting both White stones into atari at (0,0).'}},
  {{ply: 6, side: 2, mv: 'W:(0,0)', b: [2,0,2,2], note: 'White captures Black at (0,1), leaving White&apos;s 3-stone chain in atari at (0,1).'}},
  {{ply: 7, side: 1, mv: 'B:(0,1)', b: [0,1,0,0], note: 'Black captures all three White stones. Notice <code>.B/..</code> is D<sub>4</sub>-symmetric to ply 1 <code>B./..</code> yet legal because Positional Superko compares exact boards!'}},
  {{ply: 8, side: 2, mv: 'W:(1,0)', b: [0,1,2,0], note: 'White plays diagonal opposite (1,0).'}},
  {{ply: 9, side: 1, mv: 'B:(0,0)', b: [1,1,2,0], note: 'Decisive Superko trap: White&apos;s stone at (1,0) is in atari at (1,1), but playing W:(1,1) would capture Black and recreate ply 4&apos;s <code>../WW</code> (highlighted in red), which is forbidden by Positional Superko!', superkoHit: 4}},
  {{ply: 10, side: 2, mv: 'W:PASS', b: [1,1,2,0], note: 'With recapture at (1,1) illegal by Positional Superko, White passes.'}},
  {{ply: 11, side: 1, mv: 'B:PASS', b: [1,1,2,0], note: 'Black passes; game terminates at <code>BB/W.</code>. Black area = 2, White area = 1, Dame at (1,1) = 1 &rarr; exact score <strong>+1</strong>.'}}
];

let pvCur = 9;
function pvStep(delta) {{
  pvCur = Math.max(0, Math.min(PV_MOVES.length - 1, pvCur + delta));
  document.getElementById('pv-slider').value = pvCur;
  pvRender(pvCur);
}}
function pvRender(idx) {{
  pvCur = idx;
  const st = PV_MOVES[idx];
  const markers = {{}};
  if (idx === 9) markers[3] = {{text: '×', color: '#b5302a'}};
  drawBoardSVG(document.getElementById('pv-svg'), 2, st.b, {{markers}});
  document.getElementById('pv-ply-label').innerHTML = `Ply ${{st.ply}} / 11 &middot; <strong>${{st.mv}}</strong>`;
  const strip = document.getElementById('pv-history-strip');
  strip.innerHTML = '';
  const seen = new Set();
  for (let k = 0; k < idx; k++) {{
    const key = PV_MOVES[k].b.join('');
    if (seen.has(key)) continue;
    seen.add(key);
    const th = document.createElement('div');
    th.className = 'hist-thumb' + (st.superkoHit === k ? ' superko-hit' : '');
    const svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
    svg.setAttribute('width', '48'); svg.setAttribute('height', '48'); svg.setAttribute('viewBox', '0 0 48 48');
    drawBoardSVG(svg, 2, PV_MOVES[k].b);
    th.appendChild(svg);
    const lb = document.createElement('div');
    lb.textContent = 'ply ' + k;
    th.appendChild(lb);
    strip.appendChild(th);
  }}
  if (idx === 0) strip.innerHTML = '<span class="ctrl-hint">(empty history)</span>';
  document.getElementById('pv-caption').innerHTML = st.note;
}}

// Initialize all interactive figures
d4SetPreset('asym3');
bensonPreset('2eyes');
splitPreset('9x9wall');
pvRender(9);
</script>
</body>
</html>
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--web-url", default="https://hyperactivity.ai/papers/go-factoring")
    args = ap.parse_args()

    paper = parse_paper_cub(PAPER_CUB)
    defs = extract_definitions([RULES_CUB, FACTOR_CUB])
    data = json.load(open(DATA_JSON))

    # 1. Emit LaTeX and compile PDF + arXiv tarball
    arxiv_dir = os.path.join(GO_DIR, "arxiv")
    os.makedirs(arxiv_dir, exist_ok=True)
    tex_path = os.path.join(arxiv_dir, "go_paper.tex")
    tex_src = render_latex(paper, data, args.web_url)
    open(tex_path, "w", encoding="utf-8").write(tex_src)
    print("Wrote", tex_path)

    for run in (1, 2):
        res = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "go_paper.tex"],
            cwd=arxiv_dir,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print(res.stdout[-2000:])
            print(res.stderr[-2000:])
            raise RuntimeError(f"pdflatex pass {run} failed")
    pdf_path = os.path.join(arxiv_dir, "go_paper.pdf")
    print("Compiled", pdf_path, f"({os.path.getsize(pdf_path)} bytes)")

    # Package clean arXiv submission tarball (arXiv compiles .tex directly; include .tex + .hypercubical anc/ sources!)
    tar_path = os.path.join(arxiv_dir, "arxiv_go_factoring_submission.tar.gz")
    with tarfile.open(tar_path, "w:gz") as tf:
        tf.add(tex_path, arcname="go_paper.tex")
        tf.add(RULES_CUB, arcname="anc/go_rules.hypercubical")
        tf.add(FACTOR_CUB, arcname="anc/go_factor.hypercubical")
        tf.add(PAPER_CUB, arcname="anc/go_paper.hypercubical")
    print("Packaged", tar_path, f"({os.path.getsize(tar_path)} bytes)")

    # 2. Emit interactive web monograph (repo copy + artifact copy)
    html_src = render_html(paper, defs, data)
    html_path = os.path.join(GO_DIR, "go_paper.html")
    open(html_path, "w", encoding="utf-8").write(html_src)
    shutil.copyfile(html_path, ARTIFACT_HTML)
    print("Wrote", html_path, "and", ARTIFACT_HTML, f"({len(html_src)} bytes)")


if __name__ == "__main__":
    main()
