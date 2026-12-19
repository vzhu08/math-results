# Exactly 37 positive nodes in the square

**Vincent Zhu** · Research direction · 19 December 2026 · Version 1

[Paper](positive.pdf) · [LaTeX](positive.tex) · [Unrestricted minimum](README.md) · [Dated comparison](../../PRIOR-WORK.md#degree-thirteen-on-the-square)

For uniform area on the square, full symmetry means invariance of
the weighted nodes under both sign changes and coordinate interchange.
Under this symmetry, exactness through total degree thirteen with
positive weights and support in the closed square requires **at least 37 distinct
nodes**. Equality is attained in the open square. Dropping the support
condition permits 36 even with positive weights.

## Proof and checks

The [earlier lower bound](square.pdf) reduces the problem to excluding
exactly 36 nodes. The four orbit counts split into two pairs. With three
generic orbits two saturated moment matrices give conflicting singleton
masses after elimination. With two generic orbits a projection of
corank one forces a determinant equation and a sign. Eight of the ten
real roots fail this sign. The other two fail moment tests on the axes
or on the diagonals. The tests allow boundary nodes.

Run the commands below in this directory with Python and SymPy 1.14.
Leave assertions enabled. The first imports [lower.py](lower.py) and
rechecks the unrestricted lower certificates as well.

```sh
python -B lower37.py
python -B upper37.py
```

[Exact elimination](lower37.py) checks both degree-54 resultants,
the two degree-eight eliminants and ten Sturm exclusions.
[Attainment](upper37.py) uses rational arithmetic to check contraction
and strict support near the rule in Table A1. A separate AI reviewer
verified the eliminations independently, including a modular check
at 101. Another reproduced the Newton steps and certified the inverse
norm below 188613 and the residual below 1.73 times ten to the power
minus 42. These checks support the written proof. They are not peer review.

## Comparison on 19 December 2026

[Zaidi, version 1](https://doi.org/10.20944/preprints202612.0607.v1),
Proposition 9.2, Table 11 and Conclusions, gives a conditional minimum.
The 37-node construction was known. We believe the unconditional
exclusion at 36 under both constraints is new, with moderate confidence.
We checked the [author's data](https://github.com/abdelhamidzaidi/mineur-cubature-square),
the source, equivalent searches for positive symmetric square rules and
Is It Solved. No competing proof was located. A classification of all
37-node rules remains outside this argument.

Vincent Zhu directed the research. OpenAI Codex agents developed and
reviewed the proof, computed the certificates and prepared the paper.

## Formal scope

The pinned Lean 4.36.0 Comparator verified the denominator identity,
the numerator recurrence step and the nonnegative determinant for
finite positive measures. Apply the determinant lemma to the residual
weights multiplied by the respective support factors. The reduction,
eliminations, sign evaluations and existence proof remain written.

[Lean source](AstraLive/Positive.lean) can be replayed in a Mathlib project pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with `lake env lean AstraLive/Positive.lean`.
