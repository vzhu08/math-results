# The shift is extremal for the Wiener coefficient of triangular contractions

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean statements](AstraLive/Solution.lean)

[Pokhriyal's Question 7.7](https://arxiv.org/pdf/2612.25008v1#page=17) asks
whether using entries farther above the diagonal can improve the extremal
trace pairing. **The first-superdiagonal shift is optimal in every dimension.**
A unique positive scalar recurrence determines the value in the interior.

## Sharp coefficient

Let $X$ and $T$ be complex $N$ by $N$ contractions in the Euclidean operator
norm. Assume $X$ is upper triangular, $T$ is strictly upper triangular,
and $|\operatorname{Tr} X|=Na$ with $0\le a\le 1$. The largest value of
$|\operatorname{Tr}(XT^*)|/N$ is

$$
c_N(a)=\frac{1}{N}\max\left\lbrace
\sum_{i=1}^{N-1} d_i d_{i+1}\,\middle|\,
t_i,d_i\ge 0,\ t_i^2+d_i^2=1,\ \sum_{i=1}^N t_i=Na
\right\rbrace.
$$

An extremizer has $T=S$, where $S_{i,i+1}=1$ and all other entries vanish.
We have $c_1(a)=0$, $c_N(0)=(N-1)/N$ and $c_N(1)=0$.

For $N\ge2$ and $0<a<1$, impose $d_0=d_{N+1}=0$ and

$$
t_i(d_{i-1}+d_{i+1})=\lambda d_i \qquad (1\le i\le N).
$$

Together with the constraints in the maximum, these equations have exactly
one solution with $\lambda,t_i,d_i>0$ for $1\le i\le N$. Evaluating the sum
there gives the answer without a further optimization. This uniqueness
concerns the scalar data. Classification of extremizing matrix pairs and
Question 6.6 are outside the claim.

## Why the shift suffices

Write the entries of $X$ as inner products between two orthonormal systems.
Removing each vector's projection onto its partner leaves all entries above
the diagonal unchanged. Strict triangularity now makes the output energy on
every tail no larger than the input energy on the next tail. The recurrence
makes the ratios $d_i/d_{i+1}$ nondecreasing, so we can add the tail
inequalities with nonnegative weights. Completing squares gives the sharp
upper bound. A chain of two-dimensional orthogonal matrices attains it.

We believe the sharp bound against all strictly upper triangular contractions
in arbitrary dimension, together with the unique positive recurrence, is new.
See the [comparison with earlier work](../../PRIOR-WORK.md#the-wiener-coefficient-of-triangular-contractions)
for the known extremizing construction and low-dimensional cases.

## Verification

From this directory use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Analysis.Matrix.Order Mathlib.Analysis.InnerProductSpace.PiL2 Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Linarith Mathlib.Tactic.GCongr Mathlib.Tactic.FunProp
lake build Check
~~~

The [definitions](AstraLive/Defs.lean) use dimension $N=n+1$ and
unnormalized trace modulus $A=Na$. Divide the sharp value by $N$.
The predicate `sharp` includes attainment with the shift and an upper
bound over **all** admissible pairs. The trace condition allows arbitrary
complex diagonal entries.

- `Wiener.optimal` proves the maximum formula and shift attainment, including the endpoints.
- `Wiener.recurrence` proves existence, sharpness and uniqueness for the interior system.

[Check.lean](Check.lean) prints both statements and their axioms. The clean
build reported only `propext`, `Classical.choice` and `Quot.sound` for each.
The dimension-four example in the paper is a written specialization.

Vincent Zhu directed the research. OpenAI Codex developed the argument,
wrote the paper and formalized the proof. A separate Codex session reviewed
the mathematics. The preprint has not been peer reviewed.
