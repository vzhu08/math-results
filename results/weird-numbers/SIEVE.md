# Upper bounds for the count

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

**Written proof.** Fix $k\ge1$, put $M=2^{k+1}-1$, and let $W_k$ count pairs of odd primes $p<q$ for which $2^kpq$ is weird. Let $W(X)$ count all such numbers up to $X$. We keep the parameters of the [enumeration](COUNTING.md).

**Claim.** As $M$ and $X$ tend to infinity,

$$
W_k\ll\frac{M\log\log M}{\log M},
\qquad
W(X)\ll\frac{X^{1/3}}{\log X}.
$$

These estimates concern the specified prime pattern. No lower bound for the number of actual prime pairs is claimed.

## Sieve estimates used below

Write $L=\log M$ and $g(t)=t/\varphi(t)$ for positive integers $t$. All prime candidates considered below exceed $M$ unless explicitly stated otherwise. We thus only need upper bounds after removing factors up to a sufficiently small fixed power of $M$.

We use the [fundamental lemma of the sieve, Ford, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf#page=38) in the following elementary form. Suppose a set of $H$ parameters has local forbidden densities $\rho(\ell)\le2/\ell$ for primes $\ell\ge3$. If, for squarefree odd $e\le M^\eta$, the number forbidden at every prime dividing $e$ equals $H\prod_{\ell\mid e}\rho(\ell)+O(H M^{-2\eta})$, then the number left after sieving is

$$
\ll H\prod_{3\le\ell\le M^{c\eta}}(1-\rho(\ell))+H M^{-\eta},
$$

with a sufficiently small absolute $c>0$. Here and below products indexed by $\ell$ are over primes. Indeed the dimension condition follows from Mertens' theorem and the upper weights have absolute value at most one. The same proof works with a smaller fixed level exponent whenever we have a uniform power saving.

In particular, on an interval with $H\ge M^{1/10}$ integers, the number with $p=M+d$ prime is $\ll H/L$. If a second candidate is $B-m^2p$, where $B,m$ are positive integers of polynomial size in $M$, the bound for both prime is

$$
\ll \frac{H}{L^2}g(m)g(B).
\tag{1}
$$

Indeed remove the two roots at primes not dividing $mB$, and just the root of $p$ elsewhere. This gives an upper bound even if a prime divides both $m$ and $B$, when the second form vanishes identically modulo that prime. The error for modulus $e$ is at most $2^{\omega(e)}$ by the Chinese remainder theorem. The product loss compared with two roots everywhere is at most a constant times $g(mB)$ since $(\ell-1)/(\ell-2)$ divided by $\ell/(\ell-1)$ is $1+O(\ell^{-2})$.

We also need, for any interval of $U$ consecutive positive integers bounded by a fixed power of $M$,

$$
\sum_{t\text{ in interval}}g(t)\ll U+L.
\tag{2}
$$

Expand $g(t)=\sum_{e\mid t}\mu^2(e)/\varphi(e)$. The main term is $O(U)$ by convergence of $\sum_e\mu^2(e)/(e\varphi(e))$. The accumulated unit errors are $O(L)$ by the product $\prod_{\ell\le M^C}(1+1/(\ell-1))$ for fixed $C$ and Mertens' estimate.

### Two candidates with a reciprocal

For $T\asymp M^2$ and a real constant $C_0$ consider

$$
p=M+d,\qquad q=\lfloor C_0+T/d\rfloor.
$$

The number for which both are primes larger than $M$ is $\ll H/L^2$ on either of the following intervals of $H$ consecutive positive $d$.

- $D\le d\le2D$, $M^{1/4}\le D\le M$, $H\asymp D$.
- $M/L^3\le d\le M$, $H\ge M^{7/10}$.

To verify this, fix a small $\epsilon_0>0$, say $10^{-6}$. In any progression $d\equiv a\bmod e$, $1\le e\le M^{\epsilon_0}$, the condition $q\equiv b\bmod e$ selects a fractional-part interval of length $1/e$ for $(C_0+T/d)/e$. We need a power-saving discrepancy, uniform in both residues. For frequencies $1\le h\le M^{\epsilon_0}$ use the phase $h(C_0+T/(a+eu))/e$ in the progression variable $u$. Its derivative of order $r$ has constant sign and magnitude comparable to

$$
\lambda=h e^{r-1}M^2/D^{r+1},
$$

where $D$ in the second case is the lower endpoint, with a preliminary dyadic subdivision if necessary. To avoid any short end pieces in the second case, use this estimate there only when the ratio of endpoints is bounded. The application below has this property. In general split into dyadic pieces, bounding pieces shorter than $M^{0.69}$ trivially and using the same argument with $0.69$ on the others. The discarded pieces total $O(M^{0.69}L)=o(H/L^2)$.

Take $r=10$ in the first case and $r=3$ in the second. For progression length $V\asymp H/e$ both satisfy $\lambda\ll M^{-1/2}$ and $V^r\lambda\gg M^{0.06}$ for all sufficiently large $M$. The [derivative estimate of Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3) bounds the normalized exponential sums by

$$
\ll_{\epsilon,r} V^\epsilon
\left(\lambda^{1/(r(r-1))}+V^{-1/(r(r-1))}
+(V^r\lambda)^{-2/(r^2(r-1))}\right).
$$

This saves a fixed power uniformly. The Erdős–Turán inequality gives discrepancy $O(M^{-\delta})$ for some absolute $\delta>0$, including boundary points under the half-open convention. Each residue pair consequently has count $H/e^2+O(1+HM^{-\delta}/e)$ on a single interval of bounded endpoint ratio. Summing over residue pairs with $e\mid pq$ for odd squarefree $e$ gives local density $2/\ell-1/\ell^2$ at each prime. There are at most $e^2$ pairs, so the total error is $O(e^2+He M^{-\delta})$. Choosing $0<\eta<\min(\epsilon_0,\delta/3,1/16)$ makes this $O(HM^{-2\eta})$ for $e\le M^\eta$. The product is $\ll L^{-2}$. This proves the assertion.

## The branch $J=0$

For $d\ge M^{1/4}$, split into dyadic ranges $d\asymp D$, enlarging the final range if necessary. For each of $O(M/D)$ possible $K$, use the first reciprocal estimate with $C_0=M-K$ and $T=M(M-K)$. This gives $O(M/L^2)$ per range and $O(M/L)$ in total.

For $d<M^{1/4}$ first require $p=M+d$ prime. As $K$ varies with $0\le K<(M+1)/d$, split $K$ into its $d$ residue classes modulo $d$. On each, $q=\lfloor (M-K)p/d\rfloor$ runs along an arithmetic progression of step $-p$, with $\asymp M/d^2$ terms. The step is coprime to every small sieving prime, so the one-dimensional sieve gives $O(M/(dL))$ pairs for this $d$. The sum of $1/d$ over the eligible $d$ is $O(\log\log M)$, by the elementary upper-bound sieve on dyadic intervals of length $2^i$, giving $O(2^i/i)$ primes when $i\ge1$. Here the latter sieve uses $2^i$ as its size parameter.

## The branch $J\ge1$

From [the parameter bounds](COUNTING.md),

$$
0<|z|<\frac{8M}{m^2J},\qquad
0\le b<m,\qquad
d=\frac{M-mJ-b-z}{m}.
$$

Summing trivially over $m>L^2$ gives $O(M/L)$ triples. For $m\le L^2$ we may restrict to

$$
J\ll\sqrt M/m,\qquad d\asymp M/m .
\tag{3}
$$

Indeed $J+2\le |s|$ and $J|s|\le d-2$. To see the stronger first restriction, if $s>0$ the proof of the step estimate gives $J<b+z$. For $s<0$, either $-z>mJ+b$ or $J<b+z$. In all cases $J<m+|z|$, which gives (3) since $m^2\le L^4=o(\sqrt M)$. Also $|z|p<d(|s|+1)<d^2$ so $|z|<d/2$. Insert this in the formula for $d$, using $mJ+b=O(\sqrt M)$.

Fix $m,J,b$ in these ranges. Let $d$ run through the interval cut out by the displayed restrictions on $d$ and $|z|$, allowing $z=0$ to enlarge the range. Its length in integers is

$$
H\ll 1+M/(m^3J).
$$

The sum of these lengths over $b,m,J$ is $O(ML)$. The candidate values are

$$
p=M+d,\qquad q=\lfloor F(d)\rfloor,\qquad
F(d)=(M-mJ-b)(M+d)/d.
$$

For $J\le M^{1/4}$ apply the second reciprocal estimate to each interval of length at least $M^{7/10}$. Shorter intervals contribute trivially $O(L^4 M^{0.95})$. Thus this range contributes $O(M/L)$.

For $J>M^{1/4}$ write

$$
F(d)=-m^2p+B+R(d),\qquad
B=(m+1)((m+1)M-mJ-b),\qquad R(d)=z(z+mJ+b)/d.
$$

Here $z=M-mJ-b-md$ varies with $d$. On this interval $|R(d)|\ll 1+M/J^2$ by (3) and the bound on $|z|$. Also $R''(d)=2M(M-mJ-b)/d^3\asymp m^3/M$. Split at the minimum, if interior, and subdivide each monotone branch into intervals of constant $r=\lfloor R(d)\rfloor$. There are $O(1+M/J^2)$ pieces per triple $m,J,b$. Altogether there are $O(L^4 M^{3/4})$ pieces. Those of fewer than $M^{1/10}$ integers contribute $o(M/L)$.

For the other pieces apply (1) with constant term $B+r$, which is positive and $\ll M^2$ for all sufficiently large $M$. It remains to average $g(B+r)$ against the lengths. On each branch, consecutive full level intervals have decreasing real lengths as one moves away from the minimum, by convexity. A clipped first or last interval can be kept separate. Every length is $\ll \sqrt{M/m^3}$ by the lower bound for $R''$, since the change of $R$ along a monotone interval of length $u$ is at least a constant times $m^3u^2/M$. For the retained pieces the integer count is at most twice the real length. Applying (2) by partial summation to the full intervals, and (2) individually at the two ends, therefore bounds the length-weighted sum of $g(B+r)$ by

$$
\ll H+L\sqrt{M/m^3}
$$

on each branch. We can include all real intervals in this upper bound because the weights are positive. Summing after multiplication by $g(m)$ costs $O(ML)$, since

$$
\sum_{m\le L^2}g(m)\sum_{J\ll\sqrt M/m}m
\left(1+\frac{M}{m^3J}+L\sqrt{\frac M{m^3}}\right)\ll ML
$$

by convergence of $\sum g(m)m^{-3/2}$ and $\sum g(m)m^{-2}$, also immediate from (2) or the divisor expansion. The factor $L^{-2}$ in (1) gives $O(M/L)$ in total, finishing the estimate for $W_k$.

## Summing in $k$

We always have $n\gg M^3$. Outside the small-$d$ part of the $J=0$ branch the preceding bounds give $O(M/L)$ at each scale. Since $M+1$ doubles at each step, summing to $M\ll X^{1/3}$ gives $O(X^{1/3}/\log X)$. On the remaining branch $a<q$ implies $q>M(p+1)/(d+1)\gg M^{7/4}$, so $n\gg M^{15/4}$. Even the elementary candidate count $O(M\log M)$ summed to $M\ll X^{4/15}$ is negligible. ∎

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
