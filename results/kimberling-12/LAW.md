# A simultaneous color law for random subproducts

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#prime-separator-array) · [Study index](../../VERIFY.md#december-15-studies)

Keep the partition, logarithmic subsequence and notation of
[the previous density estimate](README.md).
Write $\chi=1,-1,0$ on $A,B,Z$ respectively, as elements of
$\mathbb Z/3\mathbb Z$. Each prime is on an axis.

**Conditional conclusion.** Suppose the common upper logarithmic
density $\delta$ of the axes exceeds $1/4$. Let $\mathcal P$ be any
finite prime set with $H=\sum_{\mathcal P}1/p$ tending to infinity.
Take $k=O(\sqrt H)$ independent samples from it with probabilities
$1/(pH)$. With probability tending to one they are distinct and
**all** subproducts $d$ satisfy
$$
 \chi(d)=\sum_{p\mid d}\chi(p).
$$
Colors of the sampled primes need not agree. The conclusion concerns
a growing random family. It is false for arbitrary products, as the
values at 2 and 4 show when prime factors are counted with multiplicity.

## Proof

For $C=A,B$ put $g_C(v)=\mu(1_C(vn))$, so $g_C(1)=\delta$.
For squarefree $e$ put
$$
 b_C(e)=\sum_{v\mid e}\mu_{\rm Mob}(e/v)g_C(v).
$$
The product of the functions $p1_{p\mid n}-1$ over $p\mid e$
has squared norm $\varphi(e)$, and these products are orthogonal
for different $e$. This follows by independence of divisibility by
distinct primes for logarithmic density. Its inner product with $1_C$
is exactly $b_C(e)$ by expanding and changing variables. Bessel gives
$$
 \sum_{e\ {\rm squarefree}}\frac{|b_C(e)|^2}{e}
 \le \sum_{e\ {\rm squarefree}}\frac{|b_C(e)|^2}{\varphi(e)}
 \le\delta .
$$
A fixed squarefree $e>1$ with $j$ primes occurs as a subproduct with
probability $q(e)\le k^j/(eH^j)$ by assigning its primes to draw positions.
The expected sum of $|b_C(e)|$ over occurring $e>1$ tends to zero.
Indeed $q(e)\to0$ pointwise, and
$$
 \sum_{e>1}e q(e)^2\le
 \sum_{j\ge1}\left(\frac{k^2}{H^2}\right)^j\frac{H^j}{j!}
 =\exp(k^2/H)-1=O(1).
$$
Use the pointwise limit on an initial finite set and Cauchy–Schwarz
with the Bessel tail on the rest. Repeated draws have probability
$O(k^2/H^2)=o(1)$ since $\sum 1/p^2$ converges. Thus for every fixed
$\eta>0$, with probability tending to one, all the draws are distinct
and both $|g_C(d)-\delta|<\eta$ for every subproduct, by Möbius inversion
and Markov's inequality.

Choose $\eta$ so $2(\delta-\eta)>1-2(\delta-\eta)$. Now use just
the partition rule $Z\setminus\{1\}=AB$. If $x,y,xy$ are subproducts
with the same nonzero color $c$, then $n$ and $xn$ cannot both have
color $-c$. Either event forces $xyn\in Z$. The two events have total
measure at least $2(\delta-\eta)$ whereas the last has measure at
most $1-2(\delta-\eta)$, impossible.

Induct on the number of primes. The empty and singleton cases hold.
A product with total zero splits by removing a single prime, hence
has opposite-colored factors and lies in $Z$. For a product with
nonzero total $a$ no split has opposite-colored factors, so the
product is on an axis. There exists a split with both colors $-a$.
Take a prime with color $-a$ if present, otherwise two primes with
color $a$ (the length in this case is at least four). Thus the
product has color $a$, completing the induction.

**Limit.** This generalizes the selection step of the earlier argument.
It does not prove the density hypothesis, and even under that hypothesis
it provides no control of consecutive integers under additive shifts.
The gap question remains unresolved here. This is a written argument.
