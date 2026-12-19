# The first gap in Jacobi anti-Gauss quadrature

**Vincent Zhu** · Research direction · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#jacobi-anti-gauss-spacing) · [All results](../README.md)

## What happens at the edge

For the weight $(1-x)^{3/2}(1+x)^{-1/2}$ all $n+1$ anti-Gauss nodes
lie strictly between $-1$ and $1$. The first node sits exceptionally
close to $-1$. In increasing order,
$$
1+y_1\sim\frac{1}{8n^4},\qquad
y_2-y_1\ge\frac{1}{6n^2},\qquad
\frac{n(y_2-y_1)}{\sqrt{1-y_1^2}}\ge \frac n3.
$$
This disproves the [spacing conjecture after (26)](https://doi.org/10.1007/s00211-020-01163-7)
of Díaz de Alba, Fermo and Rodriguez. The same example contradicts
the endpoint separation in Proposition 3.1 and the gap estimate (3.1)
of [Díaz de Alba, Fermo, Loi and Occorsio](https://arxiv.org/pdf/2607.21714v1).
The weak arcsine limit survives.

## The corrected law

Take fixed $a,b\ge -1/2$ for the weight $(1-x)^a(1+x)^b$, with the
two strict tests (2.23) and (2.24) at $n=1$ as stated in the paper.
For every $1\le j\le n$ the gap is comparable to
$$
\frac{\sqrt{1-y_j^2}+1/n}{n}
$$
with constants depending only on $a,b$. Omitting $1/n$ in the numerator
works uniformly exactly when $b>-1/2$. If $b=-1/2$, only the first gap
needs the extra term. Here $s=a+b>0$ and
$n^4(1+y_1)\to s(s+1)/16$. Reflecting gives the right endpoint law.

The key step is to evaluate the logarithmic derivative of the anti-Gauss
polynomial at $-1$. Interlacing bounds all but the largest reciprocal
distance by the corresponding sum for the Gauss rule. A phase estimate
for the Jacobi equation then separates neighboring nodes in angle.
The proof does not decide downstream interpolation results.

We believe the interior counterexample, exceptional constant and corrected
uniform law are new. See the [dated comparison](../../PRIOR-WORK.md#jacobi-anti-gauss-spacing).

## Verification

The [written proof](paper.pdf) covers the full result. The
[direct Lean proof](AstraLive/Recurrence.lean) isolates one zero within
$1/n^4$ of the endpoint, proves uniqueness through $1/(6n^2)$ and rules
out a uniform first-gap constant for the explicit recurrence in Appendix A.
This proof assumes no root arrays. The identification of the recurrence
with the original Jacobi normalization is written.

The separate
[Lean reduction](AstraLive/Solution.lean) starts with explicit Jacobi
endpoint data, two logarithmic derivative identities and strict interlacing
in `JacobiAntiGauss.Data`. It proves the limit $1/8$ and the failure of both
uniform estimates from these assumptions. It does not construct the Jacobi
data or prove the general angular comparison. All seven targets were checked
with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
using the pinned comparator. To check the proof file in a matching Mathlib
project, run the first two commands below from the directory containing the note.
The last runs [190 rational recurrence checks](check.py) with Python 3.

```sh
lake env lean AstraLive/Recurrence.lean
lake env lean AstraLive/Solution.lean
python -B check.py
```

Vincent Zhu directed the research. OpenAI Codex agents identified the
counterexample, developed the proof, carried out separate AI reviews and
prepared the article, checks and Lean code. These checks do not constitute
peer review.
