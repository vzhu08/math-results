# Where the higher derivative bound is attained

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This companion to [the Gauss inequality](README.md) is a mathematical draft. Its new arguments have not been formalized in Lean. We use $N$ for the number of nodes and $k$ for the order of differentiation. Gautschi's polynomial degree parameter is $N+k-1$ in this notation.

## Statement

Fix $N\ge1$ Gauss–Legendre nodes $t_1<\cdots<t_N=T$ and an integer $k\ge1$. Let $p$ range over real polynomials of degree at most $N+k-1$ with $p^{(j)}(-1)=0$ for $0\le j<k$ and $|p^{(k)}(t_i)|\le1$. Set $L=1+T$. Then

1. The maximum of $|p(x)|$ over admissible $p$ and $-1\le x\le T$ is achieved only at $x=T$.
2. That maximum equals $L^k/k!$ **exactly** in the following cases.

| Number of nodes | Orders giving equality |
| --- | --- |
| $N=1$ | Every $k$ |
| $N=3$ | $k=1,2,4,5$ |
| All other $N\ge2$ | $k=1$ or even $k\le N+1$ |

In the listed cases the extremizers are exactly $\pm(1+x)^k/k!$. Otherwise the maximum is strictly larger. An explicit expression in every case is provided by the signed interpolation formula below. The theorem concerns the location and normality of the largest bound. The stronger question of monotonicity of the entire sequence of bounds is separate.

The setting and interpolation formula come from [Gautschi, §2](https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=119). Compare his discussion of normality in [§4.1.2](https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol4.pdf#page=131). No claim of historical priority is made here.

## Why the last node wins

Write $q=p^{(k)}$. The positive quadrature rule gives $\int_{-1}^1 q^2=\sum_iw_iq(t_i)^2\le2$. For $k\ge2$, if $p'(x)=0$ and $-1<x<T$, write $A=x+1$. Repeated integration gives

$$
(k-1)!\,p(x)=\int_{-1}^x (x-s)^{k-1}q(s)\,ds,\qquad
\int_{-1}^x (x-s)^{k-2}q(s)\,ds=0.
$$

Subtract the multiple $A(2k-3)/(2k-2)$ of the second kernel from the first. With $u=x-s$, the squared norm of the remaining kernel is

$$
\int_0^A\left(u^{k-1}-\frac{A(2k-3)}{2k-2}u^{k-2}\right)^2du
=\frac{A^{2k-1}}{(2k-1)(2k-2)^2}.
$$

By Cauchy–Schwarz,

$$
\frac{|p(x)|}{L^k/k!}\le
\frac{k}{2k-2}\sqrt{\frac{2}{(2k-1)L}}
\left(\frac{A}{L}\right)^{k-1/2}<1
$$

since $L\ge1$. The constant sample vector already attains $L^k/k!$ at $T$, so a global maximizer cannot be interior. Compactness follows by parameterizing $p$ by its $N$ samples in the closed cube. For $k=1$ apply the strict bound at each nonconstant sign vertex in [Theorem 2](README.md). The positive constant gives $x+1<L$ at every interior point, and the other vertices give strictly less than $2-m\le L$. This proves the first assertion. The argument for $k\ge2$ works for any positive rule exact through degree $2N-2$ with last node in $[0,1]$.

## Moments of the cardinal polynomials

Let $g(x)=\prod_i(x-t_i)$, $Q_i=g/(x-t_i)$, $L_i=Q_i/g'(t_i)$, $\delta=1-T$, $d_i=T-t_i$, and

$$
B_i(r)=\int_{-1}^T (T-x)^r L_i(x)\,dx,\qquad r=k-1.
$$

The sharp constant is $\sum_i |B_i(r)|/r!$ by interpolation, while $\sum_i B_i(r)/r!=L^k/k!$. Thus a single negative moment proves strict excess. Strict positivity of all moments forces the two claimed extremizers. For $N=1$ the cardinal polynomial is identically one. Assume $N\ge2$ from now on.

**Small orders.** For $0\le r\le N$, full-interval exactness gives

$$
B_i(r)=w_i d_i^r-(-1)^r\int_T^1(x-T)^r L_i(x)\,dx
$$

with $d_i^0=1$. The tail has absolute value at most $\delta^r\sqrt{\delta w_i/(2r+1)}$ by Cauchy–Schwarz. We have $w_i\ge\delta$ by the Gauss proof. For $i<N$ the differential equation for $g$ gives

$$
\sum_{i<N}\frac1{d_i}=\frac{g''(T)}{2g'(T)}=\frac T{1-T^2}<\frac1{2\delta}.
$$

So $d_i>2\delta$ and $B_i(r)>0$ for $i<N$ and $1\le r\le N$. For $r=0$ all moments are positive by the strict part of Theorem 2. For $1\le r\le N$ the sign of $B_N(r)$ is $(-1)^{r+1}$ since $L_N$ is positive throughout $[T,1]$.

**The last moment never switches again.** Write $L_N(T-u)=\sum_{j=0}^{N-1} b_j u^j$. For real $r\ge0$,

$$
L^{-r-1} B_N(r)=\sum_{j=0}^{N-1}\frac{b_j L^j}{r+j+1}.
$$

The numerator over the common denominator has degree at most $N-1$. The alternating signs at $r=1,\ldots,N$ already force $N-1$ distinct roots. Thus the sign for every $r\ge N$ is $(-1)^{N-1}$. In particular this proves strict excess at all higher orders for even $N$.

**The other moments.** Since $(T-x-d_i)L_i(x)=(T-x)L_N(x)g'(T)/g'(t_i)$,

$$
B_i(r+1)-d_iB_i(r)=\frac{g'(T)}{g'(t_i)}B_N(r+1).
$$

For $i<N$ and integers $r\ge N-1$ the right side has sign $(-1)^{i-1}$. Hence $B_i(r)/d_i^r$ increases strictly for odd $i$ and decreases strictly for even $i$. In particular, once an even-indexed moment becomes negative it stays negative. Each such moment eventually does so, as $(r+1)L^{-r-1}B_i(r)\to L_i(-1)$ by the same finite expansion, of sign $(-1)^{i-1}$.

For $N=3$, $T=\sqrt{3/5}$ and $L_2(x)=1-x^2/T^2$. Thus

$$
L^{-r-1}B_2(r)=\frac{2L}{T(r+2)}-\frac{L^2}{T^2(r+3)}.
$$

This is positive at $r=4$ and negative from $r=5$ onwards. The other two moments are positive for $r\ge3$. This accounts for the exceptional order $k=5$.

## The first order beyond exactness for odd $N\ge5$

Take $i=N-1$, $a=t_i$, $d=T-a$, $r=N+1$. Put $G=\int_{-1}^1g^2$. The integral minus the Gauss sum for a polynomial of degree at most $2N$ is its $x^{2N}$ coefficient times $G$, by subtracting that coefficient times $g^2$. The leading coefficient of $(T-x)^{N+1}L_i(x)$ is $1/g'(a)<0$. The tail estimate above is valid at every order. It gives

$$
B_i(N+1)\le(1+2^{-(N+1)})w_i d^{N+1}-G/|g'(a)|.
$$

To compare the terms, apply the same integration error identity to $(1-x^2)g'Q_i$, whose leading coefficient is $-N$. Its integral is $(N+1)G$ by integration by parts, since $((1-x^2)Q_i)'$ has leading coefficient $-(N+1)$ and $g$ is orthogonal to lower degrees. Thus $w_i(1-a^2)g'(a)^2=(2N+1)G$. With $c_N=2^{-N}\binom{2N}N$ the leading coefficient of the usual Legendre polynomial, $G=2/((2N+1)c_N^2)$ by the Legendre norm formula. Since $w_i\le2$,

$$
R=\frac{w_i d^{N+1}|g'(a)|}{G}
\le(2N+1)c_N\,\frac{d^{N+1}}{\sqrt{1-a^2}}.
$$

For $N=5$ we have $0.53<a<0.55$ and $T<0.91$, directly from $P_5(x)=x(63x^4-70x^2+15)/8$. Hence $R<11\cdot8\cdot0.38^6/0.83<1/2$.

For $N\ge7$, interlacing gives $a>0.70$. Indeed $P_7(x)=x(429x^6-693x^4+315x^2-35)/16$ has signs $+,-,+$ at $0.70,0.85,1$. Therefore $d<0.30$ and $1-a^2>d$. Using $c_N\le2^N$,

$$
R<(2N+1)0.6^N\sqrt{0.30}<1/2
$$

by the value at $7$ and successive ratios. Consequently $B_{N-1}(N+1)<0$ and the recurrence keeps it negative forever. Together with the small orders this completes the classification. ∎

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
