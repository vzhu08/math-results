# Deterministic block gradient complexity under coordinate smoothness

Vincent Zhu (research direction) · 19 December 2026 · Version 2

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Exact examples](check.py) · [Prior work](../../PRIOR-WORK.md#deterministic-block-gradient-complexity)

## Result

Let a differentiable convex function have positive block smoothness
constants $L_b$ and a minimizer within initial weighted distance $R$,
where the squared norm is $\sum_b L_b\|x_b\|^2$. After $N=pK$ calls on
$p\ge2$ blocks the deterministic minimax objective gap satisfies

$$
\frac{pR^2}{192K^2}\le \mathcal E_{p,K}\le \frac{2pR^2}{(K+1)^2}.
$$

The upper bound uses fixed cyclic rows with memory. It collects a full
gradient in one cycle and applies accelerated gradient in weighted
coordinates. The exponent-two upper bound answering Conjecture 5.2 already follows
from the all-block specialization of APPROX. The paper also gives a
self-contained variant with denominator $K(K+1)$.

The lower bound allows an arbitrary deterministic choice of point,
block and output. Each query returns one partial gradient and the function
value. Dimension $8K+3$ per block suffices, or $2K$ for the fixed rows.
A single quadratic matches the entire adaptive transcript. The proof
spreads each new direction over blocks missed in the current group of
queries. Section 4 compares the result with an expected randomized upper
bound using exactly the same radius. The leading constant, memoryless
case and scalar-block lower bound are outside this result.

## Prior work and novelty

**Believed novel** · 19 December 2026 · Moderate confidence

[Kamri, Hendrickx and Glineur](https://arxiv.org/pdf/2507.20773v2#page=17)
gave a numerical fit near exponent 1.47 for two blocks in equation (8).
[Fercoq and Richtárik](https://arxiv.org/pdf/1312.5799#page=10) already
imply the upper bound. With one summand, all blocks sampled and no
regularizer, Theorem 1 gives $v_b=pL_b$. Algorithm 1 reads every partial
at the same point with predetermined coefficients. These calls can be
serialized in cyclic order. Theorem 3, equations (26)–(27), gives the
claimed upper bound with no initial objective term.
[Kamri and coauthors](https://arxiv.org/pdf/2507.16675v2#page=27) studied
specific coordinate descent updates. Their Theorem 3.2 and Remark 3.2
allow deterministic block choices within that model. [Sun and Ye,
Theorem 3.1](https://arxiv.org/pdf/1604.07130#page=10) analyze cyclic
coordinate descent on quadratics. Neither allows arbitrary adaptive
query points and output in its lower bound.
[A-CODER](https://arxiv.org/pdf/2303.16279#page=4) already accelerates a
cyclic method with a different update and smoothness description.
[Woodworth and Srebro](https://arxiv.org/pdf/1605.08003#page=4) used
rounds of hidden information for finite sums. Their oracle supplies
information on a component function. Here the replies must all come from
one coordinate-smooth objective. We believe the sharp joint order for this
block oracle, in particular the lower bound against adaptive deterministic
queries, is new. We claim no priority for cyclic acceleration or the upper bound.

## Verification

A separate AI reviewer supported both bounds and the dimension argument.
The paper gives the proof. Run `python -B check.py` for 54 exact row tests
and 270 finite adaptive replays. These use the simpler equal-component
construction with extra local dimensions. They illustrate transcript
consistency and do not verify the universal lower bound. No Lean result
is claimed.

OpenAI Codex agents located the question, developed and reviewed the
proof, tested examples and drafted the paper under Vincent Zhu’s direction.
