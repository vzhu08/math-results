# A finite-prime test for a tangent in Erdős #50

**Vincent Zhu** · Research direction · Research note v2 · 13 December 2026

**Written.** Partial progress on Erdős 50. The finite-prime equivalence was already known. This note records an alternative argument.

[Results index](../../README.md)

The [Erdős problem 50](https://www.erdosproblems.com/50) asks whether the distribution function $F$ of $\varphi(n)/n$ can have a positive finite derivative anywhere. This note does not settle that question. It gives a proposed equivalence, a quantitative obstruction and a conditional local limit. The arguments are analytical and have not been formalized.

**Priority correction, 13 December 2026.** We withdraw any suggestion that the converse originated in [version 1](https://github.com/vzhu08/math-results/blob/1ce9b3a76093861155a2aec5c157731317290a0f/results/totient-tangents/README.md). The public repository eliottcassidy2000/math already contained [a forward implication dated 10 December](https://github.com/eliottcassidy2000/math/blob/658f559f34a9140d199ad2ad4a994df0489dd101/05-knowledge/results/erdos50_power_cutoff_signed_deconvolution_short_prime_intervals_20261210.md) and [a converse dated 11 December](https://github.com/eliottcassidy2000/math/blob/35202d041e218947339ac36309575c473b90c550/05-knowledge/results/kaczynski_erdos50_fixed_power_converse_full_pnt_range_20261211.md) for the same range $30/43<\alpha<1$. The latter requires only dyadic scales. Our hypothesis of vague convergence on all scales implies the dyadic interval hypothesis because the limiting measure gives zero mass to endpoints. The derivative conclusion is the same. Our proof below can be read as an alternative derivation.

The conditional size estimate below is also a consequence of [the 11 December lower-tail calculation, section 1](https://github.com/eliottcassidy2000/math/blob/640545c54d36d614de8cd9e38ff4c3ebcdde60e1/05-knowledge/results/ramanujan_erdos50_dickman_information_gap_at_positive_derivative_20261211.md) and the conditional prime process. In the notation here, the normalized lower-prime log product dominates the first selected exponent $U$ up to an error tending to zero in probability. The earlier calculation uses $\log(p-1)$, which is at most $\log p$. Truncation and integration of the limiting tail give a lower bound of $\alpha+\alpha\log(1/\alpha)$ for the limit inferior of the expectation. The remaining band adds at least $1-\alpha$ by the conditional Poisson limit and truncation. This gives the bound below without claiming priority for it. We compared the written statements and arguments. We have not independently verified the earlier proofs.

**Other prior work.** On December 11, before this draft, Cinna Davis's team [posted](https://github.com/1337isnot1337/solved-conjectures/issues/223#issuecomment-7633263546) a [proof](https://github.com/1337isnot1337/solved-conjectures/blob/a809bf44204ecdcafbf39cf6c5ad6028a9250141/research/bounty-continuation-2026-11-21/erdos50/PRIME-BANDS.md) of the forward implication $1\Rightarrow2$ at the same cutoff and the joint conditional Poisson law on prime bands. Their [source note](https://github.com/1337isnot1337/solved-conjectures/blob/a809bf44204ecdcafbf39cf6c5ad6028a9250141/research/bounty-continuation-2026-11-21/erdos50/SOURCES-DECEMBER.md) calls this a necessary condition. We make no priority claim for the forward cutoff or the Poisson phenomenon.

## Model and conclusions

Let $B_p$ be independent Bernoulli variables of mean $1/p$ over primes. Put

$$
a_p=\log\frac p{p-1},\quad S=\sum_p a_pB_p,\quad
\mu=\mathcal L(S),\qquad \nu_X=\mathcal L\left(\sum_{p\le X}a_p B_p\right).
$$

The law of $Z=e^{-S}$ is the distribution in the problem. For finitely many primes this follows from the Chinese remainder theorem. The remaining contribution to the logarithm has expectation bounded by $\sum_{p>X}a_p/p\ll1/(X\log X)$ both in the model and for uniform integers up to any cut-off, giving the limit by truncation. We use the classical continuity of $F$, reviewed in [Toulmonde, §1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83896).

For $0<t<1$, put $x=-\log t$. Then $F'(t)$ exists and is finite precisely when the distribution function of $\mu$ has a finite derivative at $x$, with value $D=tF'(t)$. Equivalently $\mu(x+h\,\cdot)/h$ tends vaguely to $D$ times Lebesgue measure as $h\downarrow0$. The equivalence follows by taking intervals or approximating their indicators from both sides.

**Finite-prime test.** Fix $30/43<\alpha<1$. Write $T=\log(1/h)$, $X=h^{-\alpha}$ and $Y=1/h$. For every $D\ge0$ the following are equivalent.

1. The distribution function of $\mu$ has derivative $D$ at $x$.
2. The measures $\nu_X(x+h\,\cdot)/h$ converge vaguely to $D$ times Lebesgue measure.
3. The following measures converge vaguely as indicated, with $\gamma$ Euler's constant.

$$
\frac1{hT}\sum_{\substack{n\ \mathrm{squarefree}\\P^+(n)\le X}}
\frac{1}{\varphi(n)}
\delta_{(\log(n/\varphi(n))-x)/h}
\ \longrightarrow\ e^\gamma\alpha D\,du .
$$

Include $n=1$. The last equivalence is immediate by independence and Mertens' product theorem. The nontrivial issue is that the omitted part above $X$ has expected size much larger than $h$. One cannot simply delete that part by a first-moment estimate.

**Endpoint and approximation obstructions.** $F'_+(0)=0$ since $\mathbb E[Z^{-s}]$ is finite for each fixed $s>0$ by its Euler product. On the other hand $\Pr(Z\ge1-u)\gg1/\log(1/u)$ for small $u$. Exclude all primes up to $2/u$, then apply Markov's inequality to the independent remaining logarithmic tail. Thus the derivative from the left at $1$ is infinite. The same argument, forcing the finitely many primes of a given squarefree $n$ on, shows the left derivative is infinite at $t_n=\varphi(n)/n$.

More generally, at **any** finite derivative point $t\in(0,1)$, for every sequence of squarefree $n$ with $d=|t_n-t|\to0$ and $d>0$,

$$
\varphi(n)d\log(1/d)\longrightarrow\infty .
$$

Otherwise take a subsequence on which the expression is bounded. Each prime of $n$ is at most $\varphi(n)+1<d^{-2}$ for small $d$. Specify the prime support up to $2d^{-2}$ to be exactly that of $n$, an event of probability $\gg1/(\varphi(n)\log(1/d))$. With conditional probability tending to one the remaining log tail is at most $d^2$. The resulting mass in $[t_n-d^2,t_n]$ would be $\gg d$, contradicting differentiability at $t$, which gives $o(d)$ by subtraction at the two endpoints.

## Transfer identity

For a compactly supported Lipschitz function $f$, write

$$
J_h(\eta)=h^{-1}\int f((y-x)/h)\,d\eta(y),\qquad
M_T=\sup_{u\ge h}\mu([x-u,x+u])/u,\qquad
A_T=\prod_{X<p\le Y}(1-1/p).
$$

Write $\rho$ for the image of $\mu$ under $y\mapsto x-y$. The key assertion is

$$
A_TJ_h(\nu_X)=J_h(\mu)
-\frac{\int f}{T}\int_{[h,h^\alpha]}\frac{d\rho(v)}{v}+o_f(M_T).
\tag{1}
$$

Here $\alpha$ is fixed and $\int f$ is ordinary Lebesgue integration. We prove (1) for arbitrary $x$. In particular the errors do not presuppose the boundedness of $M_T$.

### The very small jumps

Let $R=\sum_{p>Y}a_p B_p$, and $V=\sum_{p\le X}a_p B_p+R$ with law $\eta$. Then $\mu\ge A_T\eta$ as measures and $A_T\to\alpha>0$. Since $\mathbb E R\ll h/T$, independence and $\Pr(R\le h)\to1$ imply that $\nu_X([x-Ch,x+Ch])\ll_C hM_T$ for each fixed $C\ge1$.

Also $\mathbb E[R\,1_{\{|V-x|\le Ch\}}]\ll_C h^2 M_T/T$. Indeed in each summand, condition on $B_p=1$. The law with that bit forced on is coupled to $V$ by a shift of at most $a_p\le2h$, so the conditional probability is bounded by $\eta([x-(C+2)h,x+(C+2)h])$. The corresponding estimate with $V-R$ in the indicator follows immediately by independence. If $\operatorname{supp} f\subset[-C,C]$, either endpoint must lie there after scaling for the two evaluations to differ. Lipschitz continuity now gives $J_h(\eta)-J_h(\nu_X)=O_f(M_T/T)$.

### Inverting a finite block

Put $\lambda_p=1/(p-1)$ and abbreviate $X<p\le Y$ by $p\in I$. In the algebra of finite signed measures under convolution,

$$
A_T\eta=\mu*\prod_{p\in I}(\delta_0+\lambda_p\delta_{a_p})^{-1}.
$$

Each inverse has an absolutely convergent geometric series. For a multiset $S_0$ of primes of $I$, use multiplicities in defining $k=|S_0|$, $b=\sum_{p\in S_0}a_p$, $w=\prod_{p\in S_0}(-\lambda_p)$, and $l=\max(\{h\}\cup\{a_p:p\in S_0\})$. Then $b\le kl$. Every nonempty multiset has a unique residual multiset after removal of one largest jump, even with repetitions. Thus

$$
J_h(\mu)-A_TJ_h(\eta)=
\sum_{S_0} w
\sum_{\substack{p\in I\\a_p\ge l}}\lambda_p
\int h^{-1} f((a_p+b-v)/h)\,d\rho(v).
\tag{2}
$$

All fixed moments of $k$ under the absolute weights are bounded uniformly. In fact $\sum|w|\,2^k=\prod_{p\in I}(1-2\lambda_p)^{-1}\ll_\alpha1$ for sufficiently large $T$, by Mertens' theorem.

### Smoothing one prime

Write $H=h^\alpha$. For each fixed $k$, uniformly over the residual multiset, the inner sum of (2) equals

$$
\left(\int f\right)
\int_{[l,H]} \frac{d\rho(v)}{v\log(1/v)} + o_{f,k}(M_T)
\tag{3}
$$

with empty intervals contributing zero. Both the original sum and the main term are $O_f((k+1)M_T)$ uniformly in $k$.

Here are the details. The jump measure $\sum_{p\in I}\lambda_p\delta_{a_p}$ is locally approximated by $du/(u\log(1/u))$ on windows of length $O_f(h)$ in $[h,H]$. More precisely, on any dyadic piece $[U,2U]$ therein, integration of $f((u+b-v)/h)$ over any subinterval against the difference of those two measures is

$$
o_f\left(\frac{h}{U\log(1/U)}\right)
$$

uniformly in $b,v,U$ and the subinterval. To check this, partition the support into cells of length $\delta h$ for fixed small $\delta>0$. Under $p=(1-e^{-u})^{-1}$ such a cell has length comparable to $\delta hp^2$ in the prime variable. Since $p\gg X$ there is a fixed $\epsilon>0$ with $\delta hp^2\gg p^{17/30+\epsilon}$, precisely because $2-1/\alpha>17/30$. Use [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) on whole cells. Longer prime intervals can be partitioned into comparable subintervals within its upper range $p^{0.99}$. The weight times the absolute Jacobian is exactly $p$, and $p/\log p=(1+O(u))/(u\log(1/u))$. Across one cell the relative variation of these factors is $O(\delta)$. Each partial end cell costs $O(\delta h/(U\log(1/U)))$ by enlarging it to a whole cell. First let $T\to\infty$ and then $\delta\to0$. For cells near an endpoint use the unrestricted prime measure and clip to the block. The endpoints $a(Y),a(X)$ differ from $h,H$ by $O(H^2)=o(h)$, absorbed in the same end-cell error.

For any nonzero contribution from a dyadic piece, $l\le2U$ up to the negligible endpoint adjustment, so $|v|\ll_f(k+1)U$. This region has $\rho$-mass $O_f((k+1)U M_T)$. After division by $h$ the piece thus costs $O_f((k+1)M_T/\log(1/U))$, with a little-oh error for the replacement at fixed $k$. The sum of $1/\log(1/U)$ over all dyadic pieces between $h$ and $H$ is $O_\alpha(1)$. This proves the uniform bounds and permits the replacement by integration over $l\le u\le H$.

It remains to replace the smoothed kernel by its mass. In the resulting double integral the part with $u\le 2Tl$ costs $O_{f,k}(M_T\log T/T)$ by the same dyadic estimate. For $v\in[Tl,H-Ch]$ the entire window centered at $v-b$ lies inside $[l,H]$ for large $T$, and throughout it $u/v=1+O_{f,k}(1/T)$. Thus on this range the $u$ integral agrees with the kernel in (3) to relative scale $O_{f,k}(1/T)$ in absolute error, using $\int |f|$ in that error. Outside it, contributions with $v<Tl$ have $u\le 2Tl$. Contributions with $v>H-Ch$ have $u\asymp H$ unless $H\le 2Tl$, which was already covered. The corresponding discarded ranges on the right of (3) also cost $O_{f,k}(M_T\log T/T)$. This proves (3), including the case $l>H$.

### Summing back

The absolute moment bound allows truncation in $k$ uniformly and then removal of the truncation. At fixed $v\in[h,H]$, the total signed weight of residual multisets with $l\le v$ is

$$
\prod_{\substack{p\in I\\ a_p\le v}}(1+\lambda_p)^{-1}
=\prod_{\substack{p\in I\\ a_p\le v}}(1-1/p)
=\frac{\log(1/v)}{T}+o(1)
$$

uniformly by Mertens' theorem. Substitution into (2)–(3) proves (1).

## Recovering the derivative

If the derivative is $D$, then $M_T=O(1)$ and $G(u)=\rho([0,u])=Du+o(u)$. Integration by parts gives $T^{-1}\int_{[h,H]}v^{-1}d\rho(v)\to(1-\alpha)D$. As $A_T\to\alpha$, (1) gives the desired convergence for $\nu_X$.

Conversely assume the finite-prime convergence. Take $f\ge1_{[-1,1]}$ compactly supported Lipschitz with $\int f<2.1$. The integral correction in (1), before multiplication by $\int f$, is at most $((1-\alpha)+1/T)M_T$ by integration by parts. Thus for all large $T$,

$$
\mu([x-h,x+h])/h\le C+c M_T,\qquad c<1 .
$$

Taking the supremum over all earlier $T'$ up to $T$ and using $M_{T'}\le M_T$ bounds $M_T$ uniformly. The initial segment is bounded by the total mass and the fixed minimum radius there.

Set $g(s)=e^sG(e^{-s})$. The correction is now bounded uniformly. Approximate $1_{[-1,0]}$ above and below by compact Lipschitz functions in (1). Both limiting contributions depend only on the integral of the test function, with a uniformly bounded coefficient, so the approximation error tends to zero. Another integration by parts gives

$$
g(T)=\alpha D+\frac1T\int_{\alpha T}^Tg(s)\,ds+o(1).
$$

Consequently $\limsup |g(T)-D|$ is at most $1-\alpha$ times itself. This proves $g(T)\to D$. Substituting back in (1) for arbitrary Lipschitz tests gives the two-sided tangent. The local bounds justify extension by uniform approximation to continuous compactly supported tests. ∎

## What prime support would look like near a differentiability point

Suppose $0<D<\infty$. Conditional on $|S-x|\le h$, the selected primes in $(X,Y]$ in coordinates $\log p/T$ converge to a Poisson point process on $[\alpha,1]$ with intensity $du/u$. In particular, on this range conditioning leaves the limiting point process unchanged.

To see this, take a continuous $z:[\alpha,1]\to[0,1]$ and write $z_p=z(\log p/T)$. Weight the law of $S$ by $\prod_{p\in I} z_p^{B_p}$, obtaining a subprobability measure $\mu_z$. In (2) replace the inverse factor for $p$ by

$
\frac{\delta_0+z_p\lambda_p\delta_{a_p}}{\delta_0+\lambda_p\delta_{a_p}}
=\delta_0+(1-z_p)\sum_{m\ge1}(-\lambda_p)^m\delta_{m a_p}.
$

Here division is convolution with the inverse. The left side of (2) becomes $J_h(\mu)-J_h(\mu_z)$. The new residual multiset weights are $w\prod_{p\text{ distinct in }S_0}(1-z_p)$. The outermost prime receives the extra factor $1-z_p$, except when it still occurs in the residual multiset. For a fixed nonempty residual multiset there is at most one such outer prime, the one giving its largest jump. Including the factor there as well changes the result by $O_f((k+1)M_T/(hX^2))$ before the absolute multiset weight, since $\lambda_p\ll1/X$ and the contributing $\rho$-mass is $O_f((k+1)M_T/X)$. The total error tends to zero.

In (3) the extra continuous factor can be evaluated at $\log(1/v)/T$, by the same cell approximation and uniform continuity, extending $z$ constantly beyond the endpoints. The residual weight product for $a_p\le v$ is now

$
\prod_{\substack{p\in I\\a_p\le v}}\left(1+\frac{z_p-1}{p}\right)
=E_z(\log(1/v)/T)+o(1),\qquad
E_z(s)=\exp\left(\int_s^1(z(u)-1)\frac{du}{u}\right),
$

uniformly by Mertens and approximation by step functions. The derivative assumption gives $G(v)=Dv+o(v)$, so the correction in (3) after summation tends to

$
D\left(\int f\right)\int_\alpha^1(1-z(s))E_z(s)\frac{ds}{s}
=D\left(\int f\right)(1-E_z(\alpha)).
$

For the weighted integration step one can first approximate the continuous factor $(1-z)E_z$ uniformly by step functions in $s$ and integrate by parts over each corresponding $v$ interval. Hence $J_h(\mu_z)\to D E_z(\alpha)\int f$. Approximation of the interval indicator and division by the unweighted probability give the claimed Laplace functional.

There is a compensating necessary bias among the smaller primes. Let $n_Y=\prod_{p\le Y}p^{B_p}$. Then

$
\liminf_{T\to\infty}
\mathbb E\left[\left.\frac{\log n_Y}{T}\right|\,|S-x|\le h\right]
\ \ge\ 1+\alpha\log(1/\alpha).
$

Indeed with conditional probability tending to one the log tail above $Y$ is $\le h$, by the same one-bit estimate as above applied to $S$. Restrict to configurations with at most $K$ selected primes in the block, for fixed $K$. Let $U$ be their least coordinate, with $U=1$ for an empty block. Removing them and the tail gives $|\log(n_X/\varphi(n_X))-x|\ll_K e^{-UT}$. The approximation obstruction then forces $\log n_X/T\ge U-o(1)$ uniformly there. No exact anchor equals $x$ under the derivative hypothesis. Add the block coordinates, pass to the limit with the count cutoff, and let $K\to\infty$. The Poisson sum of coordinates has mean $1-\alpha$. The limiting minimum has mean $\alpha+\alpha\log(1/\alpha)$ because its survival function on $[\alpha,1)$ is $\alpha/u$. This proves the inequality, compared with unconditional mean tending to $1$. It does not bound this conditional expectation from above.

## The remaining obstacle

A positive finite derivative would require the weighted squarefree sums to fill every bounded interval in the rescaled coordinate with the stated density. The approximation obstruction rules out individual atoms of comparable normalized mass. Many small terms could still combine to give that density. The argument supplies no contradiction for those terms.

[Chiron's Lean project](https://reservoir.lean-lang.org/@ChironTheCentaur/Erdos50) covers singularity and several exclusions. A separate [AI-assisted working report](https://erdosproblemaday.com/report/50) studies irrational points with infinite upper derivative. We have not established that the transfer identity is historically new. The full derivative question remains open in the sources checked.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
