# A sharp inequality for polynomials sampled at Gauss nodes

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Lean.** The Lean proof uses explicit quadrature assumptions. Higher derivatives and strict equality cases have written arguments.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Finite checks](check_moments.py) · [Where the higher derivative bound is attained](HIGHER.md)

Theorems 1 and 2 have Lean proofs under the quadrature hypotheses below. The later [higher derivative theorem](HIGHER.md) and the strict equality discussion have mathematical proofs here only. Priority remains under review.

## The question

Let $-1<t_1<\cdots<t_N<1$ be the Gauss–Legendre nodes on $[-1,1]$, $N\ge1$, and put $T=t_N$. Suppose that $p$ is a real polynomial of degree at most $N$, that $p(-1)=0$, and that $|p'(t_i)|\le1$ at each node. How large can $|p(t_i)|$ be?

**Theorem 1.** The sharp upper bound is $1+T$. In fact

$$
|p(b)-p(a)|\le \max\{b-a,1+T\}
\qquad(-1\le a\le b\le1).
$$

In particular $|p(x)|\le1+T$ throughout $[-1,T]$. Equality is attained by $p(x)=1+x$ at $T$. Equivalently the maximum absolute row sum of the inverse Gauss collocation differentiation matrix with left boundary value zero is $1+T$. Indeed the derivative samples determine $p'$ by interpolation, and integration then determines $p$.

The only Gauss hypotheses used in Lean are distinct interior nodes and exactness for ordinary integration through degree $2N-1$ with weights $w_i$. These characterize the Gauss rule. In the customary definition by the zeros of the Legendre polynomial, divide a test polynomial by that polynomial. Orthogonality kills the multiple, and interpolation integrates the remainder. Conversely, exactness makes the monic node polynomial orthogonal to all degrees below $N$. The identification with the named Legendre polynomials is background mathematics outside the formalization.

## A short proof

**Theorem 2.** For any $N$ distinct real nodes with nonnegative quadrature weights exact through degree $2N-2$ on $[-1,1]$, put $m=\min_i w_i$. Under the same degree and derivative constraints,

$$
|p(b)-p(a)|\le \max\{b-a,\,2-m\}.
$$

**Proof.** Write $q=p'$. The integral of $q$ over $[a,b]$ is linear in the $N$ sampled values. Its maximum on their cube occurs at a sign vector. This reduction is the interpolation argument of [Gautschi, Theorem 2.1](https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=119). All positive signs give $q=1$. For every other vertex use the pointwise inequality $4q\le(1+q)^2$ and positivity of the square to get

$$
\int_a^b q
\le\frac14\int_{-1}^{1}(1+q)^2
=\sum_{i\,:\,q(t_i)=1} w_i \le 2-m.
$$

The weights sum to $2$ by exactness on constants. Negating $q$ gives the other direction. This also works for a measurable subset in place of the interval with its length replaced by its measure.

For $b>a$ the first inequality for every vertex other than the positive constant is strict, since $(1-q)^2$ has positive integral over $[a,b]$. Thus whenever $b-a\ge2-m$, the only maximizer of the signed integral is $q=1$. For the absolute value both signs are possible. In particular in Theorem 1 the largest row is uniquely the last, and its entries are strictly positive. A zero or negative entry would allow a different maximizing sign vector or a larger value.

The Lean proof avoids the finite-dimensional optimization step. If $r=\min_i q(t_i)<1$, attained at $j$, then

$$
2(1-r)\int_a^b q
\le(1-r^2)(b-a)+\int_{-1}^1(q-r)^2
\le(1-r^2)(b-a)+(1-r)^2(2-w_j).
$$

Divide by $2(1-r)$ to obtain a convex combination. If $r=1$, interpolation suffices. ∎

**Proof of Theorem 1.** It remains to show $m\ge1-T$. Write $g(x)=\prod_i(x-t_i)$, $Q_i(x)=g(x)/(x-t_i)$, and $L_i=Q_i/g'(t_i)$. Exactness gives $w_i=\int_{-1}^1 L_i^2>0$. On $[T,1]$ every factor of $L_N(x)=\prod_{j<N}(x-t_j)/(T-t_j)$ is at least one. Hence $w_N\ge1-T$. We include a derivation that $w_N$ is a smallest weight.

The numbers $w_i(1-t_i^2)g'(t_i)^2$ are constant. To compare $i\ne j$, integrate the derivative of $(1-x^2)g(Q_i-Q_j)$. Its integral vanishes at the endpoints and the derivative has degree at most $2N-1$ by leading-term cancellation. In the quadrature sum only $i,j$ survive, with opposite signs.

Next integrate the derivative of $(1-x^2)Q_i^2$, also exact. Only the $i$th node contributes. Using $g''(t_i)=2Q_i'(t_i)$ gives

$$
(1-t_i^2)g''(t_i)-2t_i g'(t_i)=0.
$$

Consequently $((1-x^2)g')'=c g$ for some constant $c$, by degree and the $N$ roots. The function

$$
E(x)=(1-x^2)g'(x)^2-cg(x)^2
\quad\text{satisfies}\quad E'(x)=2xg'(x)^2.
$$

Thus $E$ increases weakly on the nonnegative half, where the weights decrease weakly. By symmetry of Gauss nodes and weights, $w_i\ge w_N$ for every $i$. Alternatively, as in Lean, reflect the quadrature. Exact integration of $(T+x)Q_i^2$ at the reflected nodes gives a nonnegative sum, whereas the original rule gives $w_i(T+t_i)Q_i(t_i)^2$, so $-t_i\le T$. Apply the nonnegative-half argument and the extreme-weight estimate to the reflected rule to bound the weights on the negative half. This proves $w_i\ge1-T$ and completes the proof. ∎

**Radau.** Theorem 2 applies to the right Gauss–Radau rule, which is exact through degree $2N-2$. It gives $|p(x)|\le 2$ everywhere on $[-1,1]$, sharp at the endpoint $1$. The value $2$ was already known at the nodes.

## What the sources establish

- [Hager's 2015 problem](https://people.clas.ufl.edu/hager/files/prize.pdf) states the two bounds, including the sharper Gauss value. [Hager, Hou and Rao, §2](https://people.clas.ufl.edu/hager/files/gauss.pdf#page=5) discuss numerical evidence. [Gautschi, 2018, p. 269](https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=117) discusses the conjecture and [§4.1.2](https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=131) studies positivity and monotonicity computationally. We do not establish strict ordering between every pair of consecutive row norms.
- [Hager's publication notes](https://people.clas.ufl.edu/hager/papers-and-software/) credit Xiang-Sheng Wang on October 13, 2017. The ¥10,000 award is closed. [Lemma 10.1 of Hager, Hou, Mohapatra, Rao and Wang](https://userweb.ucs.louisiana.edu/~xxw6637/papers/COAP2019.pdf#page=36) gives the Gauss interval $[1+T,2]$ and the Radau value $2$. Theorem 1 identifies which endpoint of the Gauss interval is exact.
- [Chen, Du, Hager and Yang, 2019](https://link.springer.com/article/10.1007/s10589-019-00099-5) discuss weighted Euclidean estimates. The full text was unavailable in this search. [Steinman's 2024 thesis, §2.4](https://repository.rice.edu/server/api/core/bitstreams/f5f082b5-0906-4ed4-88e5-dcaed01e3b5c/content#page=30) still gives $2$ as the Gauss upper bound.
- Searches for the sharp constant by problem name, matrix norm, collocation method, and author combinations, including arXiv, public GitHub work and public AI mathematics indexes, turned up no earlier all-degree proof in the material checked. This is a limited search result. Unindexed work and later versions remain possible.

## Reproduce the formal results

Use Lean as pinned in [lean-toolchain](lean-toolchain) with the Mathlib revision in [lakefile.toml](lakefile.toml). From this directory, run

```sh
lake exe cache get
lake build Hager
lake env leanexport Hager -- Hager.interval_bound Hager.gauss_weights Hager.gauss_bound Hager.hager_gauss Hager.radau Hager.sharp > .lake/h.export
lake env leanchecker --from-export .lake/h.export
```

[Hager.lean](Hager.lean) assembles the six statements. [Norm](Hager/Norm.lean) proves Theorem 2. [Weight](Hager/Weight.lean), [Equation](Hager/Equation.lean), [Energy](Hager/Energy.lean) and [Extreme](Hager/Extreme.lean) supply the weight bound. A fresh build and replay succeeded on December 12, 2026. All six axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The replay checks the exported declarations with Lean's default kernel. It does not certify historical priority.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
