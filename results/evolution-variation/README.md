# Semibounded variation on evolution spaces

Version 1 · December 20, 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex)

A bound on the time integral of a function’s size still allows
very large values on short intervals. Which nonlinear operators
keep their negative pairings small even on these concentrated inputs?
[Kasyanov’s Problem 4](https://arxiv.org/pdf/2612.25675v1#page=26)
asks for an exact test and for the answer in a diffusion model.

[Theorem 1](paper.pdf#page=2) gives a test using only the operator
and the two spaces. Let $W$ be separable and reflexive, continuously
embedded in a real Banach space $X$. Let $B:X\to X^*$ be continuous
and bounded on bounded sets. We seek a continuous seminorm $q$ on $X$
that is compact on $W$ and controls the defect
$D(u,v)=\max(0,-\langle Bu-Bv,u-v\rangle)$ by a function of
$q(u-v)$ that is little-oh of its argument on each $X$-ball.

For positive integers $n,m$, collect all $w\in W$ for which some
$u,v$ of $X$-norm below $n$ and some $0<t<1/m$ satisfy

$$
\|u-v-tw\|_X<t,\qquad D(u,v)>t/n.
$$

Close this set under weak limits of sequences in $W$, repeating
as needed to obtain the smallest weakly sequentially closed set.
**The estimate holds exactly when, for every $n$, some $m$ keeps
zero outside this closure.** In the evolution setting the witnesses
$u,v$ can be step functions and $t$ rational. The closure is still
an infinite condition.

The key step is to exclude a whole ball at each scale by rescaling.
One can then build nested convex sets avoiding the witnesses. Their
union, enlarged by the open unit ball of $X$, gives the desired
seminorm. We believe the [criterion](../../PRIOR-WORK.md#an-evolution-space-criterion)
is new, with moderate confidence.

## Two strict separations

[Theorem 2](paper.pdf#page=3) gives two examples on the same weighted
Hilbert triple for every $1<p<\infty$. A pulse in a transverse direction
passes Kasyanov’s necessary condition (6.5), yet every admissible
seminorm misses its effect. Conversely, a bounded map with increasingly
steep ramps gives two-sided variation while violating the sufficient
condition (6.6). We believe [both separations](../../PRIOR-WORK.md#separating-the-two-pointwise-tests)
are new, with moderate confidence.

## Nonlocal diffusion

Let $V$ be a real Hilbert space of dimension at least two, $J$ its
Riesz map, and $\ell$ a nonzero continuous linear functional. For a
continuous, bounded, uniformly positive scalar coefficient $a$, apply
$v\mapsto a(\ell(v))Jv$ pointwise in time on $X=L^2(0,T;V)$.

[Theorem 3](paper.pdf#page=4) proves that **only constant coefficients
work**. For a nonconstant coefficient, the estimate fails for every
continuous seminorm on every positive-radius $X$-ball centered at zero.
Two short pulses with different coefficients have distance of order
$t$ and a defect at least proportional to $t$. Kasyanov’s result
on balls with a time derivative bound remains valid. We believe this
[obstruction](../../PRIOR-WORK.md#diffusion-on-bochner-balls) is new,
with moderate confidence.

## Verification

From this directory, with Python 3.7 or later and the pinned Lean
toolchain, run

```console
python -B check.py
lake build Check
```

The [script](check.py) checks 432 concentration examples and 432
diffusion examples in rational arithmetic. These illustrate the proof.

The pinned Comparator verified [AstraLive.diffusion_pulse](AstraLive/Solution.lean)
only. Given $a>b$, $t>0$ and $2t(b+c(ar-bs)(r-s))\le a-b$, it bounds
the scalar pairing on page 5 by $-(a-b)t/2<0$. The construction of the
pulses, the limiting argument and the first two theorems are written
proofs. The [build check](Check.lean) uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It reports only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents developed the
arguments, prepared the paper and checks, and reviewed the proofs.
The paper has not been peer reviewed.
