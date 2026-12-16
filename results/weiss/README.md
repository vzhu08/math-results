# Rank-one noise separates the two stochastic Weiss tests

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

**Proposed counterexample.** One noise direction drives infinitely many
modes. Testing it at any one scale gives bounded energy. Summing the
energy over all scales gives infinity. The resulting process has no
invariant probability on the Hilbert space.

This note addresses the uniform condition printed in 2012. We reserve
judgment on priority in the [dated comparison](../../PRIOR-WORK.md#two-stochastic-weiss-conditions).
The [companion theorem](BANDS.md) characterizes that condition for
nonnegative self-adjoint operators and shows when it suffices.

## Claim and sources

[Haak and van Neerven, Operators and Matrices 6 (2012), 767–792](https://files.ele-math.com/articles/oam-06-50.pdf#page=23)
ask in Conjecture 5.3 whether (a) existence of an invariant measure,
(b) radonification by $(-A)^{-1/2}B$, and (c) uniform $\gamma$-radonification
of the scaled resolvents are equivalent. We use their Definition 2.1 on
[p. 769](https://files.ele-math.com/articles/oam-06-50.pdf#page=3).
**Both implications from (c) to (a) and to (b) fail**, even with bounded
self-adjoint generator on a Hilbert space and one-dimensional noise range.

For comparison, [Abreu, Haak and van Neerven, manuscript dated 15 June 2012,
Theorem 1.1 and (1.2)](https://arxiv.org/pdf/1206.3656#page=2)
for the [2013 article](https://doi.org/10.1112/jlms/jdt003) test a square
function over all scales. The [published abstract, 13 March 2013](https://academic.oup.com/jlms/article-abstract/88/1/181/840348)
also uses a Gaussian sum over scales. Their theorem is consistent with this example.

## The diagonal model

Let $H=E=\ell^2(\mathbb N_{\ge1};\mathbb R)$. Use complexifications for
resolvents. Set $a_j=2^{-j}$, $D e_j=a_j e_j$, $A=-D$ and
$B h=\langle h,e_1\rangle b$ for any real $b\in E$. Write $d_j=b_j/\sqrt{a_j}$.
For the counterexample take $b_j=\sqrt{a_j}$, so $\|b\|=1$ and $d_j=1$.

Hilbert space has cotype 2. The positive self-adjoint $D$ is bounded and
injective with dense range (all finite sequences belong to it). It is sectorial
of angle zero by the spectral theorem, with bounded $H^\infty$ calculus on
every sector of positive angle less than $\pi$ since $f(D)$ multiplies each
coordinate by $f(a_j)$. Zero is not an eigenvalue, so its value there plays
no role. The semigroup $S(t)=\exp(-tD)$ is a strongly stable analytic
contraction by the diagonal formula and dominated convergence. $B$ is
Hilbert–Schmidt. The stochastic convolution exists on every finite interval
since $\int_0^t\|S(s)B\|_{\rm HS}^2\,ds\le t\|b\|^2$.
The noise direction $b$ in the example is not an eigenvector of $A$.
Thus the simultaneous diagonalization argument on p. 790 does not apply.

## A single choice at each basis vector

Write $u_\lambda=\sqrt\lambda(\lambda+D)^{-1}b$. The family in (c) is
$T_\lambda h=\langle h,e_1\rangle u_\lambda$. For any orthonormal basis
$(h_k)$ and any choices of $\lambda_k$, the second moment of a Gaussian
sum over a finite set $F$ is exactly

$$
\mathbb E\Big\|\sum_{k\in F}\gamma_k T_{\lambda_k}h_k\Big\|^2
 =\sum_{k\in F}|\langle h_k,e_1\rangle|^2\|u_{\lambda_k}\|^2 .
$$

Hence boundedness of the vectors $u_\lambda$ suffices by Parseval and the
$L^2$ Cauchy criterion. It is also necessary. Choose a basis for which
$\langle h_k,e_1\rangle=\sqrt3\,2^{-k}$, possible by an orthogonal map
between unit vectors. If the norms were unbounded, choices with
$\|u_{\lambda_k}\|\ge2^k$ would prevent even the terms from tending to zero.

For $r=|\lambda|>0$ and $\operatorname{Re}\lambda\ge0$, one has
$|\lambda+a|^2\ge r^2+a^2$ for $a>0$. The scalar inequality

$$
\frac{ra}{r^2+a^2}\le
4\left(\frac r{r+a/2}-\frac r{r+a}\right)
$$

follows after cancellation from
$4(r^2+a^2)-(2r+a)(r+a)=2r^2-3ra+3a^2>0$.
Summing telescopes. When $d$ is bounded, this gives

$$
\|u_\lambda\|^2\le \sum_{j\ge1}|d_j|^2
\frac{r a_j}{r^2+a_j^2}\le4\|d\|_\infty^2 .
$$

Conversely $\|u_{a_j}\|^2\ge |d_j|^2/4$ from the $j$th term. Every
sector in (c) contains the positive axis. Thus **(c) holds exactly when
$d\in\ell^\infty$**.

## Inverse powers and invariant probability

$D^{-1/2}b$ has coordinates $d_j$ whenever defined. Hence (b) holds
exactly for $d\in\ell^2$, as the resulting rank-one map is Hilbert–Schmidt.
For $d_j=1$ the operator is undefined at $e_1$.

Here is a direct proof for (a). Under any invariant probability, write $X$
for the initial state independent of future noise. At time $t$ the $j$th
coordinate is the sum of $e^{-a_jt}X_j$ and a centered Gaussian of variance
$d_j^2(1-e^{-2a_jt})/2$. Letting $t\to\infty$ shows that $X_j$ must be
centered Gaussian of variance $v_j=d_j^2/2$. In the counterexample these
laws are all $N(0,1/2)$, impossible since coordinates of an $\ell^2$ vector
converge to zero almost surely. No independence between coordinates is needed.

More generally let $Y_N=\sum_{j\le N}X_j^2$ and $m_N=\sum_{j\le N}v_j$.
Gaussian fourth moments and Cauchy–Schwarz give
$\mathbb E Y_N^2\le 3m_N^2$. Splitting the expectation at $m_N/2$
and applying Cauchy–Schwarz gives
$\mathbb P(Y_N\ge m_N/2)\ge1/12$ if $m_N>0$.
Unbounded $m_N$ would contradict $\mathbb P(\|X\|^2\ge R)\to0$.
Conversely, when $\sum_j v_j<\infty$, the vector of integrals
$b_j\int_0^\infty e^{-a_j s}\,dW_s$ against a common real Brownian motion
belongs to $L^2(\Omega;E)$ by Itô isometry. Splitting the integrals at $t$
gives the independent sum of the convolution law at $t$ and the image of
the full law under $S(t)$, by time reversal on $[0,t]$ and stationary
independent increments. This proves invariance. Thus (a) also means
$d\in\ell^2$.

## All scales on the same direction

Equation (1.2) in the later manuscript instead sums
$\sum_{n\in\mathbb Z}\|u_{2^n}\|^2$ for this rank-one $B$.
The terms $n=-j$ alone dominate $\sum_j |d_j|^2/4$.
For the upper bound interchange the nonnegative sums. With $x=2^n/a_j$,
the coefficient of $|d_j|^2$ at scale $n$ is $x/(1+x)^2\le\min(x,1/x)$.
These bounds sum to 3 over $n$ for every $j$ by shifting the dyadic index.
The continuous square function likewise integrates to $\sum_j |d_j|^2$
since $\int_0^\infty a_j/(\lambda+a_j)^2\,d\lambda=1$.
These two criteria detect precisely $\ell^2$.

Even compactness of the scaled family after taking closure does not repair
(c). Take $d_j=1/\sqrt j$. Truncating at $N$ gives a uniformly small tail
in Hilbert–Schmidt norm, at most $2/\sqrt{N+1}$ by the same estimate.
The truncated families are bounded in finite-dimensional spaces and hence
totally bounded. The full family is therefore relatively compact, yet
$\sum_j |d_j|^2$ diverges.

## Proof status and reproducibility

The counterexample and the two characterizations above are written proofs.
AI systems developed and checked the arguments and drafted the Lean proofs
under Vincent Zhu's research direction. A separate AI review supported
the mathematical argument. It has not been peer reviewed.

[Weiss.separation](AstraLive/Separation.lean) proves the finite estimate 4
for arbitrary nonnegative weights of total mass at most one and arbitrary
positive radii. It also proves that the two diagonal sums equal $N$ and
$N/4$. In zero-based indices take $a_j=2^{-(j+1)}$ and use the squared
Parseval coefficients as the weights. [Weiss.band_weights](AstraLive/Bands.lean)
proves the scalar bounds in the companion. The operator theory, passage to
infinite sums and stochastic claims remain outside these Lean statements.

Run `lake build` here with the included `lean-toolchain` and `lakefile.toml`.
Both declarations should compile. The checked versions are Lean 4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The sandboxed
Comparator accepted both with `propext`, `Classical.choice` and `Quot.sound`.
