# An exact distribution for pure equilibria in three-player games by counting column types

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#three-player-pure-equilibrium-distribution)

## Result

For three independently and uniformly generated strict rankings of the pure profiles, the paper computes the distribution of the number of pure Nash equilibria in every positive box of strategy counts. It groups columns by type, counts matchings within levels and uses truncated coefficients to combine levels. For fixed smallest dimension, the bit cost is polynomial in the middle dimension and the logarithm of one plus the largest dimension.

## Scope and verification

The cost comparison is with Zeilberger's C26 exhaustive subset loop. The same calculation gives all partial Latin rectangle counts by weight. The numerical examples are credited to earlier enumerations where applicable.

The manuscript gives a written proof supported by a separate AI review. Lean accepted the statement with its proof left open. Vincent Zhu directed the research. OpenAI Codex located the question, developed and checked the argument, and prepared the manuscript.
