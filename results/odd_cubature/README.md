# The first gap in odd spherical cubature

**Vincent Zhu** · Research direction · 19 December 2026 · Version 1

[Preprint](odd.pdf) · [LaTeX](odd.tex) · [Prior work](../../PRIOR-WORK.md#the-first-gap-in-odd-spherical-cubature) · [Exact moment check](scott.py)

## Result

On the real unit sphere in $n$ variables, let $h=\binom{n+m-1}{m}$.
For $n\ge3$ and $m\ge2$, exactness through degree $2m+1$ for uniform
surface area requires either $2h$ nodes or at least $2h+2$. This holds
for distinct nodes with arbitrary nonzero real weights. Equality at
$2h$ forces positive antipodal pairs of equal weight within each pair.

In four variables the minimum for degree five is **22**, even with
signed weights. A positive rule attains it. This leaves open the
classification of formulas at two nodes above the Fisher bound.

## How the proof works

Even exactness through degree $2m$ forces the homogeneous evaluation
rank at degree $m+1$ to be at least $\min(D,h+2)$, where $D$ counts
directions modulo sign. If the rank grew by only one with two or more
surplus directions, testing a dependence on cardinal polynomials times
linear forms would put all surplus directions in a common plane.
A rotating harmonic on that plane then forces every direction outside
it to be perpendicular to it. A mixed fourth moment rules this out.
For odd exactness the two consecutive ranks sum to at most the node
count. This yields the gap even for an indefinite weight matrix.

At 20 nodes in four variables the ten directions would be equiangular,
contradicting the degree of an integer characteristic polynomial.
The gap excludes 21. Run `python -B scott.py` in this directory with
assertions enabled to check all 126 moments through degree five at 22.
The script tracks square roots exactly. Independent AI reviews supported
the first positive argument and the final signed proof. These are
mathematical reviews by models, not peer review.

## Prior work on 19 December 2026

[Putterman, p. 6](https://arxiv.org/abs/2012.08109) formulates the
minimum problem. [Cheng and Yu, Theorem 3.4](https://arxiv.org/abs/2609.40210v1)
exclude one extra node for positive formulas on the ordinary two-sphere.
[Cheng and Yu, Sections 2–4](https://arxiv.org/abs/2612.03094)
prove antipodality for equal weights at small excess (Theorem 1.3 and
Corollary 3.1), including one extra node. Equations (3.1)–(3.3)
use consecutive ranks on unpaired points and a trace estimate.
Section 4 contains the ten-line obstruction and gives 24 for equal
weights (Theorem 1.4). We use all nodes in the orthogonality argument
since unequal pairs may fail to cancel. The new step for four
variables is the exclusion of 21 with variable weights.
[Scott, equation (5.38)](https://arxiv.org/abs/0711.1017) gives the
eleven lines and weights used for attainment. We believe the general
rank bound, the signed exclusion and the matching spherical lower bound
of 22 are new, with moderate confidence. We found no matching result
in searches for signed formulas, weighted designs or equivalent
projective formulations.

Vincent Zhu directed the research. OpenAI Codex agents scouted the
question, developed and reviewed the proof and prepared the article
and the exact checks.

## Proof status

The argument is a written proof. Lean verification is deferred. The
moment calculation checks the construction only.
