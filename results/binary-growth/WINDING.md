# Small terms cannot approach a fixed root of unity too closely

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proof and checks. See the
[main note](README.md) for the source and scope.
We believe the [bound on the common divisor](../../PRIOR-WORK.md#rational-directions-in-a-binary-recurrence)
is new.

Use the [notation and index bound](GROWTH.md). Suppose
$n\ge C\log(2h)$ and $|u_n|\le R^{2n/3}$.
For the nearest integer $j$ to $k\theta/\pi$, $k=n-1$, we have

$$
\gcd(k,j)\ll\log(2h).
$$

Consequently, for every rational $a/d$ with $d\ge1$ and
$n\ge C' d\log(2h)$,

$$
\left|\frac{\theta}{\pi}-\frac ad\right|
\ge\frac{1}{2dk}\gg\frac1{d\log B}.
\tag{1}
$$

In particular the conjectured uniform lower bound holds for
each fixed start in a shrinking neighborhood of any fixed
rational direction. For example, there are absolute $c,C''>0$
such that $|A|\le c\sqrt B/\log B$ and
$n\ge C''\log(2h)$ imply $|u_n|> B^{n/3}$. Use $a/d=1/2$
and the elementary bound $|\arcsin x|\le\pi |x|/2$ on $[-1,1]$.

## Proof

Let $g=\gcd(k,j)$ and $\ell=k/g$. By GROWTH,
$k\ll\log R$, $h\le R^{1/5}$. The phase equation (1) there gives

$$
2k\theta-2\arg(1-q/\alpha)=2\pi j+O(R^{-n/3})
$$

with the small principal argument, so
$|\theta/\pi-j/k|\ll h/(kR)$. If the gcd bound holds,
the reduced denominator of $j/k$ is bigger than $d$ in the
range of (1) here. The rational separation $1/(dk)$ then
proves (1), since $dh/R=o(1)$.

Suppose $g\ge M\log(2h)$ with $M$ sufficiently large.
Using $k\ll\log R$ and increasing $M$, we may require $g\ge6$ and

$$
(Pg^2)^\ell h^{\ell+1}\le R^{1/4}.
\tag{2}
$$

Indeed the logarithm on the left is at most
$k(3\log h+2\log g)/g$. Form

$$
T(x)=x^\ell(1-q/x)^{-1/g}
=\sum_{s\ge0} c_s q^s x^{\ell-s},
\qquad
c_s=\frac{\prod_{r=0}^{s-1}(1+rg)}{g^s s!}.
$$

Use the power series branch about $q/x=0$. Because $g\mid j$,
the phase equation gives
$|T(\alpha)-T(\beta)|\ll R^{\ell-n/3}=o(R^{-3})$.

For $p\nmid g$ each block of $p^a$ consecutive numerator
factors contains one multiple of $p^a$, absorbing $v_p(s!)$.
For $p\mid g$ use $v_p(s!)\le s$. Hence $g^{2s}c_s$ is integral.
In the polynomial part $s\le\ell$ a common denominator is
$(P g^2)^\ell$. Its difference at $\alpha,\beta$ is therefore
either zero or of magnitude at least $R^{-1/4}$, since
$(\alpha^i-\beta^i)/(\alpha-\beta)$ is integral and
$|\alpha-\beta|\ge1$.

The first omitted term in the difference has magnitude

$$
c_{\ell+1}|q|^{\ell+1}\frac{|\alpha-\beta|}{R^2}.
$$

For $s\ge1$, $1/(gs)\le c_s\le1$ and $c_s$ is decreasing.
By (2) this first magnitude is at least
$R^{-9/4}/(g(\ell+1))$ and at most $2R^{-3/4}$.
All later terms together have relative magnitude at most
$\sum_{r\ge2} r(|q|/R)^{r-1}=o(1)$, by factoring the difference
of inverse powers. Since $g(\ell+1)\le2k\ll\log R$, the tail
cannot cancel the polynomial difference if it is nonzero, and
is itself much larger than $R^{-3}$ if that difference vanishes.
Both cases contradict the phase estimate.

All constants are effective. The argument needs a large common
divisor for the polynomial degree and its denominators to be
small enough. It leaves coprime winding unresolved.
