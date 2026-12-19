# A sharp reaction bound for one-dimensional hp positivity

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#sharp-reaction-bound) · [Exact certificate](check.py)

Vincent Zhu directed the research. OpenAI Codex agents developed the proof, checked the algebra and drafted the paper.

## Result

On an interval of length L, let H be the greatest element length. Take exact continuous Galerkin elements of arbitrary positive local degrees for −u″ + κ²u = f with homogeneous Dirichlet data. If H ≤ L/2 and κ²H² ≤ τ, every nonnegative square-integrable load gives a pointwise nonnegative solution. The constant τ is the unique positive root of

    1400t⁴ + 40376t³ + 325000t² − 516600t − 2822400 = 0.

It lies between 3.08 and 3.09. A cubic and a linear element of equal lengths fail immediately above it. Sharpness concerns a uniform guarantee across this class of meshes.

[Vejchodský (2010)](https://doi.org/10.1016/j.apnum.2009.10.009) proved sufficient conditions with a technical sign check through degree ten. [Conjecture 9.1, page 22](https://users.math.cas.cz/~vejchod/DMPabs/DMP_abs.pdf#page=22) asks for all degrees under H ≤ L/3 and κ²h(L−h) ≤ γ₃ for every element length h. That implies κ²H² ≤ 3. Our reaction bound stays fixed in element units even as L/H grows.

## Method and evidence

The two exterior meshes contribute enough energy control to reduce the proof to an interval with one fixed endpoint and one Robin penalty. Decreasing reaction and penalty preserves kernel positivity by a positive resolvent series. The cubic kernel first loses its sign at an edge. For high degrees the [Poisson product formula](https://github.com/vzhu08/math-results/tree/4d150c809592a27bd5037c056371ce7180a74ce3/results/hp-positivity) leaves a positive margin that pays for reaction via a bound on the squared integral of each kernel row.

Run `python3 check.py` with Python 3.8 or later, assertions enabled. The exact rational and integer certificate covers 388 squares, 72 cubic coefficient signs, 1705 scalar intervals, two final half intervals and the negative cubic source witness. The paper explains each reduction and gives the algorithm.

An independent AI review supported the written proof and reproduced the finite certificates in separate arithmetic. This is not a peer-reviewed or fully formalized theorem.

## Prior work

We believe this sharp threshold and the resulting proof of Conjecture 9.1 are new as of December 19, 2026. The comparison is with the source theorem above and the exact Galerkin space there. [The macroelement result](https://arxiv.org/pdf/2509.00932#page=4) works with piecewise linear functions. [Variable diffusion contrast bounds](https://arxiv.org/abs/2612.19851) concern first-order elements. Neither supplies the arbitrary-degree interval result. The earlier Poisson argument has no mass term. This result treats constant reaction and homogeneous Dirichlet conditions at both ends. The broader mixed-data, variable-reaction Conjecture 5.8 in the 2011 habilitation is a separate question.
