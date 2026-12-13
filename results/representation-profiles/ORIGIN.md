# Why the convolution identity must include zero

**Vincent Zhu** · Research direction · Supplement v1 · 12 December 2026

This example concerns condition 2 of the [inverse theorem for representation profiles](https://github.com/vzhu08/math-results/blob/1cabd783f9ecfe1920576f085caa42c5b2c83626/results/representation-profiles/PROFILES.md). The condition there requires equality of measures on the closed half-line. Checking only the restriction to the open half-line can give a false positive for **every** index $0\le\rho<1$.

**The weakened test.** For each locally uniform limit $h$ of $F(t_j+\cdot)$ with $t_j\to\infty$, ask for a nonnegative locally finite measure on $[0,\infty)$ whose convolution square agrees with $x^\rho h(\log x)\,dx$ on $(0,\infty)$. Here the root may have an atom at zero. If we separately require zero mass there, the two tests coincide because $(\mu*\mu)(\{0\})=\mu(\{0\})^2$.

The bounded, uniformly continuous $F$ constructed below passes this weakened test but cannot arise from the stated representation counts. For examples in the growth ranges of the inverse theorem, take $g(x)=\log(2+x)$ when $\rho=0$ and $g(x)=x^\rho$ when $0<\rho<1$.

[Main note](README.md) · [Inverse theorem](PROFILES.md) · [Results index](../../README.md)

## Two disjoint intervals

Fix $1<b<3/2$. Choose any nonnegative continuous function $\phi$ supported on $[1,b]$ and strictly positive on its interior. Put

$$
D=2\phi+\phi*\phi,\qquad \sigma=\delta_0+\phi(x)\,dx.
$$

Then $\sigma*\sigma=\delta_0+D(x)\,dx$. Thus the desired density has a nonnegative convolution square root if we test only on $(0,\infty)$ and allow the root to charge zero.

There is **no** nonnegative measure $\mu$ on $[0,\infty)$ with $\mu*\mu=D(x)\,dx$ there. Indeed the target has support

$$
[1,b]\ \cup\ [2,2b].
$$

Every sum of two support points of $\mu$ belongs to the support of its square, by taking neighborhoods of both points. In particular doubling bounds the support of $\mu$ inside $[1/2,b]$. This support is compact, so its sum with itself is closed and is exactly the support of the square. The minimum and maximum of the support of $\mu$ must therefore be $1/2$ and $b$. Their sum $1/2+b$ falls in the gap $(b,2)$.

## A profile that passes every restricted test

Define

$$
f(t)=e^{-\rho t}D(e^t),\qquad F(t)=\sum_{j\ge1}f(t-j^2).
$$

The summands are translates of a continuous function supported on $[0,\log(2b)]$. Their supports are separated by a positive distance and the gaps tend to infinity. Hence $F$ is bounded and uniformly continuous. Its locally uniform limits under translations tending to positive infinity are zero and every translate of $f$. Indeed on any fixed compact interval at most one summand survives far enough out. The distance to the nearest center either tends to infinity along a subsequence or a subsequence of signed offsets converges. Conversely the midpoints of consecutive centers and the centers with fixed offsets realize all these limits.

For the translate $f(t+c)$ put $\lambda=e^c$. The target density is
$x^\rho f(\log x+c)=\lambda^{-\rho}D(\lambda x)$.
Push $\sigma$ forward by $x\mapsto x/\lambda$ and multiply the resulting measure by $\lambda^{-(1+\rho)/2}$. Its square has exactly this density away from zero. The zero profile uses the zero measure. The untranslated limit already fails the closed-half-line test.

## Direct obstruction to representation counts

Let $g$ be positive, measurable and regularly varying with index $\rho$. Write $r_A(n)$ for ordered representations as a sum of two members of a set $A$ of positive integers. Suppose

$$
r_A(n)=g(n)(F(\log n)+o(1)).
$$

Take $X=\exp(j^2)$ and $\mu_X=(Xg(X))^{-1/2}\sum_{a\in A}\delta_{a/X}$. The square gives mass $r_A(n)/(Xg(X))$ at $n/X$. On compact intervals away from zero the sums against continuous test functions converge to the integrals for $D(x)\,dx$ by uniform convergence for regular variation and $F(j^2+\cdot)\to f$. The mass on $[0,\eta]$ for $0<\eta<1$ is $O(\eta^{1+\rho-\epsilon})+o(1)$ by Potter's bound with $0<\epsilon<1$. The finitely many exceptional small indices contribute $O(1/(Xg(X)))$. See Bingham, Goldie and Teugels, *Regular Variation*, Theorems 1.2.1 and 1.5.6.

Consequently the squares converge vaguely on the closed half-line. The inequality $\mu_X([0,R])^2\le(\mu_X*\mu_X)([0,2R])$ gives a vaguely convergent subsequence of the roots. Its limit squares to $D(x)\,dx$ since every compactly supported continuous test function of $x+y$ has compact support on the nonnegative quadrant, where product measures converge vaguely by approximation with sums of products. This contradicts the support calculation.

The example uses only the necessary direction. It does not depend on the digit construction or establish any sufficiency theorem.

**Contributions.** Vincent Zhu directed the research. An Astra review identified the endpoint issue and the two-interval example at index zero. Codex generalized the construction and wrote the argument. This is a written proof without Lean verification. No priority claim is made.
