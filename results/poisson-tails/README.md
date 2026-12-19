# Sharp tail constants for Poisson sums

**Vincent Zhu** · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Exact finite checks](check.py) · [Earlier work](../../PRIOR-WORK.md#sharp-tail-constants-for-poisson-sums)

Take a random collection of points from a Poisson process and score
every unordered group of $r$ distinct points. The score may have
either sign. How likely is an exceptionally large total?

## The constant for signed kernels

The intensity measure $\mu$ is fixed and may have infinite mass.
Suppose the symmetric score $f$ is nonzero up to null sets, bounded,
absolutely integrable, and has all partial integrals of $|f|$
essentially bounded. Write $U_f$ for the sum. Let

$$
A=\frac{1}{r!}\sup_g \left|\int f(x_1,\ldots,x_r)
                    \prod_i g(x_i)\,d\mu^r(x)\right|,
$$

where $g$ ranges over bounded probability densities supported on sets
of finite measure. Theorem 1.1 gives

$$
-\log \Pr(|U_f|\ge t)\sim \frac{A^{-1/r}}{r}t^{1/r}\log t,
\qquad
\|U_f\|_m\sim A\left(\frac{rm}{e\log m}\right)^r.
$$

A nearly maximizing density describes how points can concentrate to
produce a large sum. To prove optimality we expand a high moment in
order of first appearance of the points. We sum all choices of a
group of previously seen points before taking absolute values. This
retains cancellations that replacing the kernel by $|f|$ can lose.
The result also covers the compensated multiple integral with the
ordered-tuple normalization in Corollary 2.2.

## When the mean of each mark vanishes

Replace each score by a bounded random mark. Given the points, marks
on different groups must be independent. The conditional expected
absolute mark must satisfy the same marginal bounds. If the conditional
mean kernel is nonzero, it gives the leading absolute tail as above.

Suppose instead that the conditional mean vanishes almost everywhere
and the conditional variance kernel $h$ is nonzero. For $r\ge 2$,
let $H$ be the same supremum as $A$ with $h$ in place of $f$.
For the marked sum $Z$, Theorem 3.1 gives, for either sign,

$$
-\log \Pr(\pm Z\ge t)
\sim \frac{2}{r}\left(\frac{r(r+1)}{4H}\right)^{1/(r+1)}
  t^{2/(r+1)}(\log t)^{r/(r+1)}.
$$

The cost of a large conditional variance and the cost of a fluctuation
at that variance both enter the constant. Subtracting the unconditional
mean leaves the first regime unchanged.

## What an edge count reveals

For a bounded-degree integrable graphex at time one with a nonzero
zero-one core, the edge count distribution determines the largest
clique size of positive density in that core, including infinity.
Corollary 4.1 allows integrable bounded private star intensities and
independent Poisson dust. Unbounded star rates can mask the core.

## Verification

These are written proofs. The finite calculation in [check.py](check.py)
compares two expansions of exact moment polynomials on a two-atom
space. It does not establish an asymptotic. No formal proof or external
peer review is claimed. We believe the sharp general constants and
the change of scale for independent centred marks are new.
[See the scope comparison](../../PRIOR-WORK.md#sharp-tail-constants-for-poisson-sums).

Vincent Zhu directed the research. OpenAI Codex agents developed and
checked the arguments and prepared the paper.
