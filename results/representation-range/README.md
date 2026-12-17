# A range obstruction for prescribed representation functions

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Three-page preprint](paper.pdf) · [LaTeX source](paper.tex) · 17 December 2026

The paper answers [the question after Theorem 1.4](https://isitsolved.com/posed/3933)
using the three-summand example below. The accompanying Lean proof is unchanged.

**Lean.** The counterexample is formalized. The all-orders criterion has a written proof. The published Theorem 1.4 stands.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Exactly when the enlarged range works](CRITERION.md)

The short counterexample below is formalized in Lean. The [characterization for all orders](CRITERION.md) is a written proof.

## The question and the answer

Fix $h\ge2$ and positive integers $b_1,\ldots,b_h$ of gcd one. Write
$$
 r_{A,\mathbf b}(n)=\#\{(a_1,\ldots,a_h)\in A^h\mid\textstyle\sum_i b_i a_i=n\},
 \qquad A\subseteq\mathbb Z_{\ge0}.
$$
Tuples are ordered and repetitions are allowed. In the problem immediately after Theorem 1.4 of [Christian Táfula, *Representation functions with prescribed rates of growth*, p. 3](https://arxiv.org/pdf/2405.01530v3#page=3) ([journal version](https://doi.org/10.1002/rsa.70088)), the proposed extension has the assumptions
$$
 (x\log x)^{1/h}\ll f(x)\ll x,\qquad
 \int_1^x f(t)\frac{dt}{t}\asymp f(x).                    \tag{1}
$$
Here $f$ is positive and locally integrable on $[1,\infty)$. All growth estimates are on a tail. Can one always achieve
$$
 |A\cap[1,x]|\asymp f(x),\qquad
 r_{A,\mathbf b}(n)\asymp F(n):=\frac{f(n)^h}{n}           \tag{2}
$$
through all sufficiently large arguments?

**No, already for three unweighted summands.** Even requiring just the second estimate in (2) is impossible for the example below. The original Theorem 1.4 has an extra range restriction. The counterexample concerns the proposed enlargement only.

The [companion proof](CRITERION.md) gives a proposed complete answer under (1). The additional condition is exactly
$$
 \sup_{x_0\le t\le x}\frac{f(t)^{h-1}}{t}\ll
             \frac{f(x)^h}{x},                            \tag{3}
$$
for some fixed sufficiently large $x_0$. At $h=2$ this is automatic and the positive result is already in Táfula. At every $h\ge3$ it can fail. The key quantity is the greatest average density of sums of **one fewer** summands at earlier scales.

## A counterexample for $h=3$

Use $q_i=2^{8^i}$ for $i=0,1,\ldots$, and write $m_i=q_i^2$. Thus $m_{i+1}=m_i^8$. For real $x\ge1$ set
$$
 f(x)^8=\max\left\{x^3,\quad\sup_i\min\left(m_i^7 x,\frac{x^{16}}{m_i^8}\right)\right\}.
$$
The supremum is finite. For $x\ge m_i$ use the first branch and for $x\le m_i$ the second to get $f(x)\le x$. Also $f(x)\ge x^{3/8}$, so $x\log x\le8 f(x)^3$. Each term defining the eighth power scales under $x\mapsto ux$ for $u\ge1$ by factors between $u$ and $u^{16}$. Thus
$$
 u^{1/8}f(x)\le f(ux)\le u^2 f(x).
$$
In particular $f$ is increasing and continuous, and for $1\le t\le x$,
$$
 (t/x)^2 f(x)\le f(t)\le (t/x)^{1/8}f(x).
$$
Integrating gives $f(x)/4\le\int_1^x f(t)\,dt/t\le8 f(x)$ for $x\ge2$.

Take $m=m_i$ very large and put $N=m^4$. Then $f(m)=m$, whereas $f(x)\le4m^{3/2}$ for $1\le x\le2N$. Indeed the earlier peaks including $i$ contribute at most $2m^{11}$ to the eighth power, later peaks at most $(2N)^{16}/(m^8)^8=2^{16}$, and the floor at most $8m^{12}$.

Suppose $c f(n)^3\le n r_3(n)\le C f(n)^3$ on a tail, where $r_k$ denotes the ordinary ordered $k$-sum count of $A$. Then $r_3(m)\ge c m^2$. Since $r_3(N)>0$, some $a\in A$ lies in $[N/3,N]$. For every $0\le t\le m$ we have
$$
 r_2(t)\le r_3(a+t)\le 192C\sqrt m.
$$
The first inequality prefixes $a$ to every ordered pair. Summing over the possible first summands in a representation of $m$ gives
$$
 c m^2\le r_3(m)\le (m+1)192C\sqrt m,
$$
which is impossible for arbitrarily large $m$. This argument even allows zero and imposes no separate hypothesis on the counting function of $A$.

## Lean verification

The main statement is [Tafula.counterexample](Tafula.lean). It quantifies over all sets of natural numbers. The constant 8 in the cubed lower growth condition and the two constants in the integral estimate are explicit. The function need only be specified on $[1,\infty)$, since both bounds and representations are eventual.

* [Envelope.lean](Tafula/Envelope.lean) defines the function and proves the peak and valley estimates.
* [Growth.lean](Tafula/Growth.lean) proves scaling, monotonicity, the range estimate, integrability of the quotient and the two integral bounds.
* [Triples.lean](Tafula/Triples.lean) defines both counts by finite sums, proves the translation bound and derives the contradiction.

The project pins Lean and Mathlib. From this directory use

~~~sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals.Basic Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Tactic.GCongr Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build Tafula
lake env leanexport Tafula -- Tafula.obstruction Tafula.regularity Tafula.no_triples Tafula.counterexample > .lake/t.export
lake env leanchecker --from-export .lake/t.export
~~~

The four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The formalization covers the ternary example. The general criterion uses probability estimates and is separate from these kernel checks.

## Context and priority

Táfula's [earlier extension of the Erdős–Tetali theorem](https://arxiv.org/abs/1807.10200) and the discussion in the later paper give the relevant positive results. In particular [Theorem 5.6 and the argument following (5.21)](https://arxiv.org/pdf/1807.10200v3#page=24) already use a maximum of earlier representation scales in the proof of propagation from a known order. Our proposed criterion uses such a maximum as a necessary condition by translation and as a sufficient condition for the base case itself. The range restriction in the later paper prevents the obstruction in (3) for large $x$ because $f(t)^{h-1}/t\ll\psi(t)\le\psi(x)\ll f(x)^h/x$ in Theorem 1.4. In particular, the example does not challenge those results. The probabilistic construction in the companion note follows the classical independent model used by Táfula, with an upper estimate that separates earlier concentrations of sums.

The same question appears in the [May 2024 preprint](https://arxiv.org/pdf/2405.01530v1#page=3) and in the [version of record](https://onlinelibrary.wiley.com/doi/full/10.1002/rsa.70088). Searches for an earlier answer included the corrected article, public AI-assisted results, GitHub issues and pull requests, Hexagon, and Cinna Davis's public repository. The [DeepMind formalization issue](https://github.com/google-deepmind/formal-conjectures/issues/10029) concerns Conjecture 1.6 of the same article. No matching counterexample or general criterion was located. We could not inspect the full text of Táfula's doctoral thesis.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
