# How many rows can distinct squares fill?

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#distinct-square-stacking-maxima) · [Verification](#verification)

## Result

We certify all 61 maximum heights listed in [OEIS A350417](https://oeis.org/A350417). In a strip of width $n$, place axis-parallel squares of distinct integral sides from 1 to $n$, each on a level base across its whole width. The score is the number of full-width rows from the floor. The theorem allows real horizontal offsets, then reduces the search to integral positions. At width 61 the maximum is 226.

## Proof and prior work

A bound for a narrower strip limits the growth of a valley in the skyline. A commuting move rule gives one edge at which to branch, and the search tries only the available lengths. Separate constructions certify the matching lower bounds.

Antoine Beaulieu posed the problem. Pontus von Brömssen corrected the entry at width 19, extended the table, and gave the earlier [width 61 drawing](https://oeis.org/A350417/a350417.svg). The contribution is a reproducible proof of the maxima. Priority for earlier values and constructions stays with those sources. The proof has no Lean verification.

## Verification

Run the following in this directory with Python 3 and a C++17 compiler.

```sh
python3 -B lower.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror upper.cpp -o /tmp/stack-upper
/tmp/stack-upper
```

The [witness checker](lower.py) checks the 872 placements in [witnesses.txt](witnesses.txt). The [upper checker](upper.cpp) checks the 61 strict upper thresholds. Independent Codex review reproduced all upper search counts and validated the lower bounds. OpenAI Codex developed the argument, programs and manuscript under Vincent Zhu's research direction.
