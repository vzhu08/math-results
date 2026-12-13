# Repeated prime factors of a unitary perfect number

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This is a written argument. It uses an earlier gap theorem and standard results of analytic number theory. The constants here are absolute but are not optimized numerically.

Write $v_p(n)=e_p$. An odd prime is **simple** if $e_p=1$ and **repeated** if $e_p\ge2$. For a unitary perfect number $n$ we have
$$
\prod_{p\mid n} (1+p^{-e_p})=2.
$$
In particular, each odd prime $r$ divides the successors $p^{e_p}+1$ with total multiplicity exactly $e_r$. The number is even, since for odd $n$ the valuation at 2 would allow only one component and that component cannot have ratio 2.

## Result

Suppose there is a repeated odd prime. Write $P$ for the smallest and $k$ for their number. For some absolute constants $c,b>0$, for sufficiently large $P$,
$$
\sum_{\substack{z\ \mathrm{repeated}\\ v_2(e_z)> c\sqrt{\log P}}}\frac1z
\ \ge\ b\log P. \tag{1}
$$
Consequently, for an absolute $C$,
$$
P\ll(\log(3k))^C.
$$
Even restricting $k$ to the primes counted in (1) gives the same conclusion for large $P$. In particular, if $v_2(e_z)\le H$ for all repeated primes, then $\log P\ll (H+1)^2$ independently of their number. The number $n/\varphi(n)$ is at least $P^b$ for sufficiently large $P$.

[Hargrave's version 6 statement, Theorem S and Theorem A](https://zenodo.org/records/24734755) gives a bound linear in $k$ for a fixed gap, and the absolute squarefree gap used here. Our improvement is asymptotic. The exponent in the logarithmic estimate could be very large. We do not deduce a uniform bound on $P$ without further restrictions.

### A stronger formulation

Let $P$ be **any** repeated odd prime of $n$. Suppose that $p^{e_p}+1<P$ for every smaller repeated odd prime $p$. Put
$$
K_0=\prod_{\substack{p<P\\ p\ \mathrm{repeated}}}p^{e_p},
\qquad
\rho_0=\prod_{\substack{p<P\\p\text{ odd},\ p\mid n}}(1+p^{-e_p}).
$$
We will prove with absolute implied constant that
$$
\log(2/\rho_0)\log P
\ \ll\ 1+\sum_{\substack{z\ge P\\ z\ \mathrm{repeated}\\ v_2(e_z)> c\sqrt{\log P}}}1/z. \tag{2}
$$
This is useful wherever a lower gap for $K_0$ is available. The odd part below $P$ is a closed configuration in Hargrave's sense. Every odd factor of its successors is smaller than $P$ and occurs with at most the available multiplicity. If $P$ is the least repeated prime, this configuration is squarefree. Since $\rho_0<2$, Hargrave's Theorem A gives $2-\rho_0>1/17645000000$. That is the only input about previously classified configurations needed for (1).

For the deduction concerning $k$, the reciprocal sum of any $k$ primes is at most $\log\log(3k)+O(1)$, by Mertens' theorem and the prime number theorem, or simply by splitting at $k^2$. The conclusion on $n/\varphi(n)$ follows by taking logarithms of its Euler product.

## 1. From a gap to a distribution of repeated primes

Write $2^a\parallel n$. Necessarily $2^a+1\ge P$. Otherwise the components below $P$ together with $2^a$ have no odd successor factor $\ge P$. The remaining components, including the power of $P$, would have to supply their whole product from their own successors. Their ratio would be an integer greater than one and the whole ratio would exceed two.

Let $T$ be the simple primes of $n$ at least $P$ and $S$ the repeated odd primes at least $P$. Define
$$
M(t)=\sum_{\substack{z\in S\\z\le t}}\frac1z,\qquad
F(u)=M(P^{\exp u})\quad(u\ge0).
$$
We have
$$
\log(2/\rho_0)\le \sum_{p\in T}1/p+O(1/P).
$$
Indeed $2^{-a}\le 1/(P-1)$ and $\sum_{z\ge P} z^{-2}\ll1/P$. Furthermore $\sum_{p\in T}1/p\le 1$ by expanding the product of their ratios.

Call a prime $p\in T\cup S$ exceptional if $p^{e_p}+1$ is divisible by some odd prime below $P$. There are $O(P/\log P)$ such primes. Each simple prime below $P$ supplies just one occurrence, and the smaller repeated primes have total exponent at most $\sqrt P\log_2 P$ because $p^{e_p}<P$. The total reciprocal contribution of exceptions is $O(1/\log P)$.

We claim
$$
\log(2/\rho_0)\log P
\ \ll\ 1+\int_0^\infty e^{F(u)-u}\,du. \tag{3}
$$

We use the following consequence of [Montgomery's large sieve, arithmetic form, Theorem 6.11 in Harper's notes](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11). Suppose integers in $[x,2x)$ avoid $\omega(r)<r$ classes modulo primes $r$ in a finite set, and
$$
\sum_r\omega(r)(\log r)/r\le \tfrac14\log x .
$$
Their count is $\ll x\prod_r (1-\omega(r)/r)$. Indeed the denominator in the sieve bound with level $\sqrt x$ is the sum of $\prod_{r\mid d}\omega(r)/(r-\omega(r))$ over squarefree $d\le\sqrt x$ supported by those primes. The unrestricted sum is $\prod_r(1-\omega(r)/r)^{-1}$. Under the probability obtained by normalization, the expected $\log d$ is the displayed sum. Markov's inequality leaves at least half the weight at $d\le\sqrt x$.

Fix a sufficiently small absolute $\delta>0$. For $x\ge P$ sieve the nonexceptional $p\in T\cap[x,2x)$ by all odd primes $r\le x^\delta$. Forbid $0$ everywhere and $-1$ when $r\notin S\cup T$. The latter is valid even for $r<P$ because exceptions were removed. The expectation condition follows from $\sum_{r\le y}(\log r)/r\ll\log y$ over primes. By Mertens' theorem, using $(1-2/r)/(1-1/r)\le \exp(-1/r)$ and $\sum_{p\in T}1/p\le1$, this gives
$$
\#\{p\in T\cap[x,2x):p\text{ nonexceptional}\}
\ll \frac{x}{\log^2 x}\exp(M(x)). \tag{4}
$$
After division by $x$, sum over $x=P,2P,4P,\ldots$. By monotonicity of $M$, the resulting sum is bounded up to an absolute factor by
$$
\int_P^\infty \frac{\exp(M(t))}{t\log^2 t}\,dt
=\frac1{\log P}\int_0^\infty e^{F(u)-u}\,du .
$$
This proves (3).

Mertens' theorem gives $F(u)\le u+O(1)$. Since also $F(u)\le \sum_{z\in S}1/z$, splitting the integral at that sum already proves (2) with the valuation restriction omitted. The second sieve below is needed for the restriction.

## 2. A uniform estimate for powers of two

For $m=2^{h+1}$, $h\ge0$, and all $Y\ge m^A$ with $A$ a sufficiently large absolute constant, we use
$$
\varphi(m)\sum_{\substack{m^A<r\le Y\\ r\ \mathrm{prime},\ r\equiv1\bmod m}}\frac1r
=\log\left(\frac{\log Y}{\log m}\right)+O(1),\qquad
\varphi(m)\sum_{\substack{m^A<r\le Y\\r\ \mathrm{prime},\ r\equiv1\bmod m}}\frac{\log r}r\ll\log Y. \tag{5}
$$

For a direct uniform estimate use [Thorner and Zaman, Corollary 1.4 and Remark 1.3](https://arxiv.org/html/2108.10878#S1.SS1). Real characters modulo powers of two have conductor dividing eight, since every unit congruent to $1\bmod 8$ is a square modulo every higher power of two. The latter follows by lifting an odd square root modulo $2^j$ using the two choices $x,x+2^{j-1}$ for $j\ge3$. The finitely many real primitive characters therefore give a uniform zero-free interval at one. Thus for sufficiently large $m$ there is no exceptional zero in the stated region, and the finitely many smaller moduli may be handled by the fixed-modulus prime number theorem with its classical error.

Consequently, writing $\vartheta$ for the log-weighted sum over primes in the progression, for $t\ge m^A$ and $A\ge12$ sufficiently large we have
$$
\frac{\varphi(m)}t\vartheta(t;m,1)
=1+O\left(\exp\left(-c_1\min\left\{\frac{\log t}{\log m},\sqrt{\log t}\right\}\right)\right).
$$
Partial summation now proves (5). For the first sum the error integral is bounded by an absolute multiple of
$$
\int_{A\log m}^{\infty}
\left(e^{-c_1 v/\log m}+e^{-c_1\sqrt v}\right)\frac{dv}{v}=O(1).
$$
In particular there is no loss depending on $h$ inside the additive error of the first estimate.

## 3. A second sieve on the repeated primes

Let $H=\lfloor c\sqrt{\log P}\rfloor$, with $c>0$ small enough. For each $0\le h\le H$, count nonexceptional $z\in S\cap[x,2x)$ with $v_2(e_z)=h$, where $x\ge P$. Set $m=2^{h+1}$. For all odd primes $r\le x^\delta$ forbid zero as before. For
$$
m^A<r\le P^\delta,\qquad r\equiv1\bmod m,
$$
also forbid the $2^h=\varphi(m)$ classes satisfying $z^{2^h}\equiv-1\bmod r$. The count of these classes follows from cyclicity. They are forbidden because $e_z/2^h$ is odd and such a prime $r$ would divide $z^{e_z}+1$. For large $P$ the range in (5) is valid simultaneously for all these $h$.

The second estimate in (5) bounds the extra expectation in the large sieve by $O(\delta\log P)$, with absolute constant. We may fix $\delta$ small enough for both applications. The additional saving in the Euler product is at most
$$
\prod_r\left(1-\frac{\varphi(m)}{r-1}\right)
\le \exp\left(-\varphi(m)\sum_r\frac1r\right)
\ll\frac{h+1}{\log P}
$$
over the indicated progression by the first estimate in (5). Thus the count for a given $h$ is $\ll (h+1)x/(\log P\log x)$. Summing to $H$ gives a bound $C(H+1)^2 x/(\log P\log x)$ with $C$ independent of $c$ for $0<c\le1$.

Summing reciprocals over dyadic intervals up to $P^{\exp u}$, and reincorporating the exceptional primes, shows that the part of $F(u)$ with $h\le H$ is at most
$$
C'\frac{(H+1)^2}{\log P}(1+u)+O(1/\log P)\le u/2+O(1)
$$
after fixing $c$ sufficiently small. Let $B$ be the full reciprocal sum on the right of (2). We have
$$
F(u)\le\min\{u,\ u/2+B\}+O(1).
$$
Split the integral in (3) at $2B$. The part below the split is $O(B)$, and the rest is $O(1)$ by exponential decay. This proves (2), including the small values of $P$ after adjustment of the absolute constant. The claimed consequences follow.

## 4. A related compactness estimate

There is also a useful bound with no assumption on the smallest repeated prime. If $\sum_{z\ \mathrm{repeated}}1/z\le D$, then the product of all ratio factors with component $p^{e_p}>X$ is at most
$$
\exp\left(O\left(\frac{e^D}{\log X}\right)\right),\qquad X\ge3.
$$
Apply (4) with all simple and all repeated primes allowed as successor factors, with no exceptions discarded. The simple contribution to the logarithm is $O(e^D/\log X)$ by the same dyadic sum. The repeated contribution is $O(1/\sqrt X)$ by splitting bases at $\sqrt X$ and using $1/p^{e_p}\le 1/X$ for the smaller ones. The power of two contributes at most $1/X$ if included.

This replaces a bound on the *number* of repeated primes by a bound on their reciprocal sum for this particular tail estimate. The argument does not exclude infinitely many repeated bases in a limit under this weaker hypothesis. It does not establish the existence of such a limit of unitary perfect numbers.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
