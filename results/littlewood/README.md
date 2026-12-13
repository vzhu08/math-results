# Infinite logarithmic dimension in the function-field Littlewood problem

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Lean.** A corollary of Badziahin, Pavlenkov and Zorin. The infinite dimension and measure statements are formalized. The exact gauges for compact families are on paper.

[Results index](../../README.md) · [Verification](VERIFICATION.md)

The main observation is that a construction over a large extension field can have its entire coefficient sequence in the small field. The number of choices at each dyadic scale still grows without bound.

## Result

Let $q$ be an odd prime power. Give $\mathbb F_q((t^{-1}))$ the absolute value $|x|=q^{\deg x}$. Write $\langle x\rangle$ for the strictly negative part. On the unit ball $I_q$ of series with only strictly negative powers let
$$
m_t(x)=\inf_{M\in\mathbb F_q[t]\setminus\{0\},\ j\ge0}
 |M|\,|\langle Mt^jx\rangle|,\qquad E_q=\{x\in I_q:m_t(x)>0\}.
$$
Use logarithmic gauges $h_s(r)=(\log(1/r))^{-s}$ for small positive $r$, with $h_s(0)=0$.

**Theorem.** For every $s>0$ we have $\mathcal H^{h_s}(E_q)=\infty$. In particular $\dim_{\log}E_q=\infty$ for every odd $q$, including $q=3$.

More precisely, put $Q=q^m$ for any $m\ge1$ and $d=(Q-1)/2$. Let $\mathcal O$ be the orbits of $z\mapsto z^q$ on the nonsquares of $\mathbb F_Q^\times$. There is a compact subset of $\{x\in I_q:m_t(x)\ge q^{-2(Q-1)}\}$ having positive finite measure at the critical logarithmic exponent
$$
s_m=\sum_{O\in\mathcal O} \log_2(q^{|O|}-1)
\ \ge\ \frac{Q-1}{2}\log_2(q-1).
$$
Thus even the lower bound on the logarithmic dimension of the sets defined by $m_t(x)\ge q^{-N}$ grows at least linearly in $N$ for fixed $q$. Take the largest power $Q=q^m$ with $2(Q-1)\le N$.

[Badziahin, Pavlenkov and Zorin, Theorem 3.2](https://arxiv.org/pdf/2608.22078#page=9) prove the bound $\frac{q-1}{2}\log_2(q-1)$ for $E_q$ by making independent choices in the construction of [Lai and Sprang](https://arxiv.org/abs/2606.00633). We use their uniform Diophantine estimate as a theorem. The extra step is to make compatible choices on Frobenius orbits in extensions of **unbounded** degree. No strengthening of the Diophantine estimate is needed.

## 1. Descent of the coefficients

Let $Z$ be the nonsquares of $\mathbb F_Q^\times$. The automorphism $F:z\mapsto z^q$ permutes $Z$. Independently for each $k\ge0$ choose a vector $a_k:Z\to\mathbb F_Q^\times$ satisfying
$$
a_k(Fz)=F(a_k(z)).
$$
On an orbit of length $e$ a representative value can be any nonzero element fixed by $F^e$. Since $e\mid m$, there are exactly $q^e-1$ such values. Each determines all other values on that orbit. There are therefore $B=\prod_{O\in\mathcal O}(q^{|O|}-1)$ choices per level. Since $q^e-1\ge(q-1)^e$, we have $B\ge(q-1)^d$.

Consider the family $K$ of series
$$
x(t)=\sum_{k\ge0}\sum_{z\in Z}
 a_k(z)\frac{t^{2^k}}{t^{2^{k+1}}-z}.
$$
Only level $k$ contributes to the coefficient of $t^{-(2j+1)2^k}$, and the coefficient there is
$$
\sum_{z\in Z}a_k(z)z^j .
$$
Raising to the $q$-th power just permutes the summands. Consequently each coefficient lies in $\mathbb F_q$. This proves descent before any approximation estimates are made.

[Badziahin–Pavlenkov–Zorin, Lemma 3.4](https://arxiv.org/pdf/2608.22078#page=10), applied over $\mathbb F_Q$, gives $m_{t,Q}(x)\ge Q^{-2(Q-1)}$. Restrict its tests to polynomials over $\mathbb F_q$. Taking negative parts commutes with extending the field and both absolute values in the product are raised to the $m$-th power when the base changes from $q$ to $Q$. Taking $m$-th roots gives the claimed bound in the original field.

## 2. The exact gauge on the family

Two choices agreeing for $0\le k<K_0$ give series at distance at most $q^{-2^{K_0}}$. In particular the parametrization is continuous from the compact product of finite choice sets. If the first differing level is $k$, the first $d$ sums at that level, for $j=0,\ldots,d-1$, cannot all agree. The Vandermonde matrix is invertible since its nodes are distinct in $\mathbb F_Q$. Thus the distance is at least $q^{-(2d-1)2^k}$.

Let $s_m=\log_2 B$. A cover by the $B^k$ prefixes of length $k$ has total $h_{s_m}$-cost at most
$$
B^k(2^k\log q)^{-s_m}=(\log q)^{-s_m}.
$$
For the lower bound use the image of independent uniform choices. A set of diameter $r>0$ small enough satisfies
$$
q^{-(2d-1)2^k}\le r<q^{-(2d-1)2^{k-1}}
$$
for some $k\ge1$. All its points of $K$ have the same first $k$ choices. It has outer probability at most $B^{-k}$, which is at most $((2d-1)\log q)^{s_m}h_{s_m}(r)$. Singletons have mass zero. Summing over covers gives strictly positive measure.

Finally $s_m\to\infty$. Given $s>0$, fix $m$ with $s_m>s$. The ratio $h_s(r)/h_{s_m}(r)$ tends to infinity, so the positive lower bound at $s_m$ gives infinite $h_s$-measure on $K\subseteq E_q$.

## Scope and priority

The argument concerns logarithmic gauges. It makes no assertion of positive ordinary Hausdorff dimension. It does not address characteristic two or the classical or $p$-adic Littlewood conjectures. In particular the question in the introduction of Badziahin–Pavlenkov–Zorin about the $p$-adic exceptional set remains open.

The [Google DeepMind formalization of the August paper](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2608.22078) treats the original fixed-field exponent. The [solresol literature update](https://github.com/solresol/function-field-littlewood/blob/7dcc87df87d963f3addf4f343b956fe6f7aaede3/results/2026-09-14-literature-update.md) also discusses that work. Searches for the title, arXiv identifier, infinite logarithmic dimension, extension fields, Frobenius descent, the [OpenAI mathematics index](https://github.com/openai/math/blob/main/overview.tex) and [Davis's repository](https://github.com/1337isnot1337/solved-conjectures) did not identify an earlier statement of this consequence. This is a short corollary of the August paper, so prior or independent discovery is quite possible.

## Formalization

The [main Lean file](Littlewood/Theorem.lean) proves `Littlewood.infinite_dimension` and `Littlewood.infinite_measure` for every finite field of odd cardinality. It uses the earlier formal definitions of the exceptional set, logarithmic gauges and dimension. The proof establishes the two infinite conclusions directly with a smaller choice of parameters. It does not formalize the exact finite exponent $s_m$ for the larger compact family.

* [Orbits](Littlewood/Orbits.lean) counts orbits of the entire Galois group. For a target positive integer $d$ the formal proof takes extension degree $d+1$ and uses independent binary signs on $d$ orbits.
* [Descent](Littlewood/Descent.lean) compares the norms and transfers the lower bound.
* [Family](Littlewood/Family.lean) proves that coefficients descend and a disagreement at level $k$ forces metric separation at least $\exp(-C2^k)$.
* [Mass](Littlewood/Mass.lean) proves a covering estimate by taking the outer probability of preimages. This avoids any measurability assumption on a chosen coding map.

The proof imports the two [formalized BPZ modules](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2608.22078/Papers/arxiv_2608_22078) on the metric space and the descent estimate, along with selected modules of [PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The original BPZ paper is by Dzmitry Badziahin, Volodymyr Pavlenkov and Evgeniy Zorin, © 2026 the authors, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The new argument extends their theorem using the AI-generated formalization by Google DeepMind. No endorsement is implied. The imported sources remain under their own terms and are fetched separately.

From this directory, with Python 3.9+ and the pinned Lean toolchain, run

~~~sh
python3 fetch.py
lake exe cache get
lake build Littlewood
lake env leanexport Littlewood -- Littlewood.infinite_dimension Littlewood.infinite_measure Littlewood.positive > littlewood.export
lake env leanchecker --from-export littlewood.export
~~~

[fetch.py](fetch.py) checks 68 files against pinned revisions and [content hashes](sources.sha256), normalizing line endings and trailing whitespace at end of file. The three source directories are needed for the build. The checker accepts an exported proof using only propositional extensionality, classical choice and quotient soundness.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
