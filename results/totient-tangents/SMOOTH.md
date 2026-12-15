# Many primes in a narrow exponent band

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#conditional-prime-bands) · [Study index](../../VERIFY.md#december-15-studies)

Let $S=\sum_p X_p g(p)$ where $g(x)=\log(x/(x-1))$ and the $X_p$
are independent Bernoulli variables of means $1/p$. Suppose its law
$\mu$ satisfies $\mu([t-h,t+h])\sim2Dh$ with $0<D<\infty$. Put
$h=e^{-L}$ and condition on $T=\{|S-t|\le h\}$. For each $q>3$ and
$\eta>0$ we obtain
$$
\lim_{\varepsilon\downarrow0}\limsup_{a\downarrow0}
\limsup_{L\to\infty}
\Pr\left(\sum_{e^{aL}\le p<e^{\varepsilon L}}
 X_p(\log p/L)^q>\eta\ \biggm|\ T\right)=0 .
$$
The order of limits matters. The product statistic involves $q=1$.
This leaves [Erdős 50](https://www.erdosproblems.com/50) unresolved. See the
[earlier work](../../PRIOR-WORK.md#totient-tangents) for the finite-prime reduction, which
predates this investigation. No originality claim for the estimates.

## Local convolution bound

Fix an integer $K\ge2$. For $P^{-K}\le h\le P^{-3/2}$, $P$ large,
$P\le Q_i\le P^{5/4}$, and $j\ge J(K)$, we claim
$$
\sum_{\substack{Q_i\le p_i<2Q_i\\
              |\sum_i g(p_i)-u|\le h}}
\prod_i (p_i-1)^{-1}
\le (CK)^j h\,\frac{\min_i Q_i}{\prod_i\log Q_i},
\qquad J(K)\sim K^3/3 .
$$
Here $C$ is absolute, the primes may repeat and $u$ is arbitrary.

Set $\delta=1/(8K)$, $z=P^{\delta/2}$ and
$G=\sum_{a\le z}\mu_M(a)^2/\phi(a)\gg\log z$, with $\mu_M$ the
Möbius function. For the lower bound use the positive lower density
of squarefree integers by the union bound over square divisors.
Define weights on $d\le z$ by
$\sum_{a\mid d}\lambda_d/d=\mu_M(a)/(\phi(a)G)$, with $d$ summed.
Inversion over multiples gives $\lambda_1=1$ and
$|\lambda_d|\le d/\phi(d)\le\tau(d)$. Indeed for squarefree $d$
the remaining sum is over squarefree $b\le z/d$ coprime to $d$,
weighted by $1/\phi(b)$ and bounded by $G$. Other $d$ have zero weight.
Expanding the gcd as a sum of totients gives
$\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/G$, with $[d,e]$ the lcm.

For $Q\in[P,P^{5/4}]$ put mass
$(2\log Q/Q)(\sum_{d\mid n}\lambda_d)^2$ at $g(n)$ for each integer
$n\in[Q,2Q)$. This measure $\nu_Q$ dominates prime masses
$\log Q/(p-1)$. On $H$ consecutive integers the sum of the squares
is at most $H/G+O(z^4)$ by counting multiples. Thus $\|\nu_Q\|\le CK$.
Write $R=P^{3/2}$. Each interval of length $1/R$ has $\nu_Q$-mass
at most $CK Q/R$, since $|g'(x)|=1/(x(x-1))$ and
$Q^2/R\ge P^{1/2}$ absorbs $z^4\log P$.

Let $F(\xi)=\int e^{2\pi i \xi x}\,d\nu_Q(x)$, $U_1=R$ and
$U_m=P^m$ for $2\le m\le K$. For $1\le m<K$ use
$$
r=m+2,\quad a_1=1/4,\quad a_m=m-5/4\ (m\ge2),\qquad
\sigma_m=\frac{(1-1/K)\min(1-\delta,2a_m/r)}{r(r-1)}.
$$
On $U_m\le|\xi|\le U_{m+1}$ one has $|F(\xi)|=o_K(P^{-\sigma_m})$.
In fact, expand the square, writing $\ell=[d,e]\le P^\delta$,
$X=Q/\ell$ and $Y=|\xi|/Q$. The $r$th derivative of $\xi g(\ell x)$
on $[X,2X]$ has constant sign and magnitude comparable to
$\lambda=YX^{-r}$ with constants depending only on $r$.
[Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3)
bounds the normalized integer sum after translation and, if needed,
conjugation, by
$$
O_{r,\rho}\bigg(X^\rho
\left[\lambda^{1/(r(r-1))}+X^{-1/(r(r-1))}
+ Y^{-2/(r^2(r-1))}\right]\bigg)
$$
for any $\rho>0$. Rounding the ends changes the normalized sum
by at most $O(1/X)$. Use $X\ge P^{1-\delta}$,
$P^{a_m}\le Y\le P^m$ and $r(1-\delta)-m\ge1-\delta$.
Choose $\rho$ sufficiently small for fixed $K$. The spare power
absorbs the logarithmic cost of expanding the square, bounded by
$O(\log P)\sum_{\ell\le P^\delta}\tau(\ell)^4/\ell$.
Here $\tau(\ell)^4\le\tau_{16}(\ell)$ follows on prime powers by
successive ratios, and the latter counts ordered factorizations.

For even integers $b\ge0$ one has
$$
\int_{-V}^V |F|^b\ll (1+V/U)\int_{-U}^U |F|^b \quad (V\ge U).
$$
Indeed $|F|^b$ is the transform of a positive measure. Its integral
against any translate of $(1-|\xi|/U)_+$ is at most the centered
one by nonnegativity of the Fourier transform of that triangle.
Cover the larger interval by the central halves of the translates.

Let $b_1=1/2$, $b_m=1$ for $m\ge2$, $M_1=0$ and
$$
M_{m+1}=M_m+2\lceil b_m/(2\sigma_m)\rceil,\qquad
J(K)=\max_{1\le m<K}\lceil M_m+(b_m+1/2)/\sigma_m\rceil.
$$
Then $J(K)\sim K^3/3$ by summing $(m+1)(m+2)$ for $m\ge5$.
Induction gives $\int_{-U_m}^{U_m}|F|^{M_m}\ll_K R$.
The new strip costs $O(P^{b_m})$ by the moment inequality and the
extra powers cancel that cost. The old interval costs a bounded
factor. Using $J(K)$ powers on each new strip saves another
$P^{-1/2}$ with strict slack, so
$\int_{R\le|\xi|\le P^K}|F|^{J(K)}=o_K(P)$.
Hölder and the mass bound therefore give at most $(CK)^j P$ for
the integral of the absolute product with the $j$ different $Q_i$.

Majorize the target interval by $\psi((x-u)/h)$ for a fixed nonnegative
Schwartz function at least one on $[-1,1]$ with Fourier support in
$[-1,1]$. Square the absolute value of the inverse transform of a
sufficiently narrow smooth nonnegative bump and rescale its amplitude.
Split frequencies using a smooth cutoff at $R$, equal to one through
$R$ and zero beyond $2R$. The high part costs at most $(CK)^j hP$.
The low part is bounded pointwise by $ChR(1+R|x-u|)^{-2}$ by two
integrations by parts, using $hR\le1$. Integrating first against
the smallest $Q_i$ by the interval bound, then the others by total
mass, gives $(CK)^j h\min Q_i$. Remove the log factors as claimed.

## Conditioning and the obstruction

Take $P=e^{vL}$, $0<v<1/2$, $K=\lceil1/v\rceil$. For any ordered
tuple of distinct primes, the remaining sum has law dominated by
$\prod_i(1-1/p_i)^{-1}\mu$, by retaining the all-zero outcome of
those primes. The probability of their selection and $T$ is thus
bounded by integrating the translated interval against $\mu$ with
weights $\prod_i(p_i-1)^{-1}$. Split $[P,P^{5/4})$ into dyadic
pieces, extending the last. For fixed choices of pieces the integral
is supported within $h+2j/\min_i Q_i$ of $t$, of mass
$O(Dj/\min_i Q_i)$ for fixed $j$ and large $P$. Apply the local
bound and divide by $\Pr(T)\sim 2Dh$. Since $\sum_Q1/\log Q=O(1)$,
the conditional chance of at least $j=J(K)$ selections in this band
has limsup at most $j(CK)^j/j!$ by counting ordered tuples.

Cover $[a,\varepsilon)$ by bands with lower exponents
$v_n=\varepsilon(4/5)^{n+1}$, stopping at $v_n\le a$. For this finite
cover take the limsup in $L$ first. The sum of the exceptional bounds
even over all $n$ goes to zero with $\varepsilon$, by factorial
growth. Otherwise the sum in the claim is
$O_q(\sum_n v_n^{q-3})=O_q(\varepsilon^{q-3})$. This proves the
stated limits. We do not control arbitrarily small exponents uniformly
in $L$, or obtain a summable first-moment estimate for the normalized log product ($q=1$) as $a$ tends to zero. The central unresolved task is to exclude a flat tangent.
