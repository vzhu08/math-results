# Local monotone decompositions of nonlocal diffusion and the sharp quadratic defect threshold

**Vincent Zhu** · Research direction · 20 December 2026 · Version 1

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact examples](check.py) · [Lean lemma](AstraLive/Solution.lean) · [Prior work](../../PRIOR-WORK.md#local-monotone-decomposition)

## A counterexample on every ball

[Kasyanov’s Problem 3](https://arxiv.org/pdf/2612.25675#page=26)
asks whether an operator with semibounded variation and radial
continuity on a reflexive space always splits on each ball as
$A=M+K$, with $M$ monotone and $K$ having a compact modulus of
continuity. The decomposition can depend on the radius.

**The answer is no.** On any infinite-dimensional real Hilbert space,
fix a unit vector $e$. [Theorem 1](paper.pdf#page=1) constructs a
norm-continuous example of the form
$A(u)=a(\langle u,e\rangle)u$, with $1\le a\le2$. On every closed
ball $B_R$ centered at zero with $R>0$, it satisfies

$$
\langle A(u)-A(v),u-v\rangle
\ge -c_R|\langle u-v,e\rangle|^{3/2}.
$$

The defect depends on just one coordinate. Yet no such ball admits
a splitting, even if we require only that $K$ send each weakly
convergent sequence to a sequence converging in norm to the image
of its limit.

The coefficient consists of small triangular tents above a constant.
Their heights keep the defect small. Their slopes make the integral
of $|a'|^2$ infinite in every neighborhood of zero, which rules out a
decomposition by the following test. We believe this [continuous
counterexample on every ball](../../PRIOR-WORK.md#local-monotone-decomposition)
is new, with moderate confidence.

## The weighted energy test

Let $a$ be continuous with $0<a_0\le a(t)\le a_1<\infty$. For the same diffusion operator, [Theorem 2](paper.pdf#page=2)
says that a splitting on $B_R$ exists exactly when

$$
a\in H^1_{\mathrm{loc}}(-R,R)
\quad\text{and}\quad
\int_{-R}^R(R^2-t^2)|a'(t)|^2\,dt<\infty .
$$

The weight is the squared radius of the cross section at coordinate $t$.
For any splitting, write $h(t)=\langle M(te),e\rangle$. For
$-R\le s<t\le R$,

$$
h(t)-h(s)\ge \int_s^t\frac{(R^2-v^2)|a'(v)|^2}{4a(v)}\,dv .
$$

One rank-one correction attains equality on every subinterval.
[Corollary 3](paper.pdf#page=3) gives a splitting for each radius
exactly when $a\in H^1_{\mathrm{loc}}(\mathbb R)$. A single splitting
valid on the entire space would require a constant coefficient.
We believe the [weighted criterion with sharp increments](../../PRIOR-WORK.md#energy-of-the-diffusion-coefficient)
is new, with moderate confidence.

## Which defects force a splitting?

Let $p(w)=\|Tw\|$ for a compact linear map into a Hilbert space.
Suppose the monotonicity pairing on a ball is bounded below by
$-c_R C(p(u-v))$ whenever $0\le p(u-v)\le\delta_R$, with
$\delta_R>0$, $c_R\ge0$ and $C$ continuous, nonnegative and $o(t)$
at zero. [Theorem 4](paper.pdf#page=3) determines when this bound
alone guarantees a decomposition. Set

$$
L=\liminf_{t\downarrow0}\frac{C(t)}{t^2}.
$$

* If $L$ is finite, subdividing a line segment gives the lower bound
  $-c_R Lp(u-v)^2$ on the whole ball. Adding $c_R L T^*T$ makes the
  operator monotone.
* If $L$ is infinite, the paper constructs a continuous counterexample
  with a rank-one seminorm for each such $C$. Even
  $C(t)=t^2\log(e+1/t)$ for $t>0$ permits failure.

We believe this [liminf criterion for a universal guarantee](../../PRIOR-WORK.md#the-quadratic-defect-threshold)
is new, with moderate confidence.

## Verification

The proofs of the operator statements are written. Run the following
in this directory with Python 3.7 or later and the pinned Lean toolchain.

```console
python -B check.py
lake build Check
```

The [script](check.py) checks 1,296 scalar comparisons and 640 power
bounds on 128 dyadic blocks using rational arithmetic. They illustrate
the minimizer and tent construction.

The pinned Comparator verified only [AstraLive.fibre_energy](AstraLive/Solution.lean).
Given the scalar inequality (5), positivity of the first coefficient
and the equation for the minimizing amplitude, it proves the bound
in (6) after clearing the denominator. The weak limit, admissibility
of the amplitude and the analytic arguments remain outside Lean.
The [build check](Check.lean) uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and reports only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents developed
the arguments, wrote the paper and checks, and reviewed the proofs.
Two independent AI reviews supported the arguments. The paper has
not been peer reviewed.
