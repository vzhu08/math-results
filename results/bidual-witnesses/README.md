# Sharp bounds for small-coefficient witnesses of normal sequences

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

[Araújo et al., Question 11.3](https://arxiv.org/pdf/2612.17760v1#page=38)
asks when a prescribed normal sequence admits bounded-combination
witnesses on **every** subsequence. A witness uses finite linear
combinations of norm at most one. Their largest coefficients tend to
zero, yet the absolute evaluations on one fixed vector have positive
limsup. The vector may depend on the subsequence.

## An exact criterion

On an infinite set $B$ of indices put
$G_B=\{u\in E^{**}:\sum_{n\in B}|u(f_n)|<\infty\}$.
Let $J$ be the canonical embedding of the original space into its bidual.

**The largest possible limsup at $z$ is the distance from $Jz$ to $G_B$.**
Thus the criterion is that for each infinite $B$, the norm closure of
$G_B$ misses at least one canonical vector. Extending a functional on
the graph of the row map gives an exact minimum formula at each
coefficient bound. The paper also treats all finite exponents together.

For canonical predual evaluations the original distance suffices.
For every $0<\delta<1$, we give a normalized weakly null sequence
where the best witness value on the unit ball is $\delta$ but the
original distance reaches one, simultaneously on every subsequence.
The example leaves open the general qualitative implication from
failure of strong normality on every subsequence.

See the [comparison with prior work](../../PRIOR-WORK.md#small-coefficient-witnesses).

## Lean verification

Use Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.Normed.Module.HahnBanach Mathlib.Tactic.Linarith
lake build Check
~~~

The [four declarations](Check.lean) depend only on `propext`,
`Classical.choice` and `Quot.sound`. The formal argument uses an
arbitrary linear map between normed spaces over the real or complex field.

- [Definitions](AstraLive/Defs.lean) specify the domain and row tests.
- [Bounds](AstraLive/Bounds.lean) normalize a row and prove the upper bound.
- [Solution](AstraLive/Solution.lean) proves the graph extension, the
  consequence of a missing row, and the sharp and positive threshold equivalences.

The identification with absolute summability, the exact finite minimum,
the limiting arguments, the projection and the example are written proofs.

Vincent Zhu directed the research. OpenAI Codex developed the proofs,
wrote the paper and formalized the abstract criterion. Separate Codex
sessions reviewed the mathematics. This preprint has not been peer reviewed.
