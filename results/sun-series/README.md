# A residue proof of Sun's series for $90/\pi$

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#sun-series) · [Study index](../../VERIFY.md#december-15-studies)

An alternative derivation of the identity. [Earlier proofs](../../PRIOR-WORK.md#sun-series) include modular approaches. We use [the October 9 reduction](https://github.com/wryan2986/General-math/blob/main/research/sun90.md) and give rational differential certificates. Only the polynomial identities are machine checked.

## Statement

For $n\ge 0$ set
$$
 B_n=\sum_{k=0}^n \binom nk\binom{n+2k}{2k}\binom{2k}k(-324)^{n-k}.
$$
We prove [Sun's equation (5.9)](https://arxiv.org/html/1102.5649v47)
$$
 \sum_{n\ge0}\frac{357n+103}{2160^n}\binom{2n}n B_n=\frac{90}{\pi}.
$$
The key is to show that the left side is an integer multiple of
$45/\pi$. Two rational differentials put it in this discrete set.
A coarse bound then identifies the integer.

## Two averages

Write $F(z)=\sum_{n\ge0}\binom{2n}n B_n z^n$ and
$\Phi(w)=\sum_{k\ge0}(3k)!w^k/(k!)^3$. By the multinomial theorem
the coefficients of $\Phi$ are bounded above by $27^k$.
Setting $j=n-k$ changes the three binomial factors in $B_n$
to $(j+3k)!/(j!(k!)^3)$. Summing first in $j$ gives
$$
 \sum_{n\ge0} B_n w^n
 =\frac1{1+324w}\Phi\left(\frac{w}{(1+324w)^3}\right).
$$
Absolute convergence holds on a neighborhood of $|w|\le 1/540$.
Indeed with all signs positive the ratio parameter is bounded by
$27|w|/(1-324|w|)^3$, which reaches $25/32$ at that radius.

Let $d\mu(t)=dt/(\pi\sqrt{t(1-t)})$ on $(0,1)$. Its $n$th moment
is $\binom{2n}n/4^n$ by the beta integral. Average the preceding
identity at $w=4zt$ for real $z$ near $1/2160$. Substitute
$b=1296z/(1+1296z)$ and $t=(1-b)u/(1-bu)$. Then
$$
 F(z)=\sqrt{1-b}\, I(b),\qquad I(b)=\int_0^1\Phi(a(bu))\,d\mu(u),
 \qquad a(s)=s(1-s)^2/324.
$$
The left side of the proposed identity is $(103+357z\partial_z)F$
at $z=1/2160$. Here $b=c=3/8$ and $z\partial_z=b(1-b)\partial_b$.

## A double contour

Use positively oriented circles $|s|=1/2$, $|x|=1/16$. Put
$$
 Y_b=s(1-b/s)^{1/2}(x+a(s))
 \left(1+\frac{4x^3}{(x+a(s))^2}\right)^{1/2}.
$$
Use the Taylor branches at 1. For $|s|\le1/2$ one has
$|a(s)|\le1/288$. On $1/16\le|x|\le1/15$ the last perturbation
has modulus at most $4(1/15)^3/(1/16-1/288)^2<1$. Thus all
branches are single valued and nonzero on a neighborhood of this
product of the $s$-circle and the $x$-annulus for $b$ near $c$.

We have
$$
 I(b)=\frac1{(2\pi i)^2}\oint\oint\frac{dx\,ds}{Y_b}.
$$
For the $x$ integral, expand the reciprocal of the last square root.
In $(-1)^k\binom{2k}k x^{3k}(x+a)^{-2k-1}$ the coefficient of $x^{-1}$
is $\binom{2k}k\binom{3k}k a^k$. Thus the inner average supplies
$\Phi(a(s))$. This function is analytic on a neighborhood of the
closed $s$-disk. The outer average weights its degree $n$ coefficient
by $\binom{2n}n b^n/4^n$, by expanding $(1-b/s)^{-1/2}$.
The expansions and their contour integrations are justified by uniform
absolute convergence at each step.

Set $P=Y_c^2=s(s-c)((x+a(s))^2+4x^3)$ and denote the normalized
double integral of $h(s)/Y_c$ by $J(h)$. Differentiating in $b$ on
the fixed contours shows that the desired value is
$$
 \sqrt{5/8}\,J\left(103-\frac{357c}2+\frac{357c(1-c)}{2(s-c)}\right).
$$

## Exact differentials and moving poles

The [explicit certificate](certificate.py) gives two tuples
$(m,r,q,A,B,D,h)$ of rational data. It uses
$$
 r_1=\frac{s(5s-3)}{972},\qquad
 r_2=-\frac{(s-1)^2(1157s^3-1170s^2+621s-108)}{1620s(7s+3)^2},
$$
with $m_1=6,\ m_2=-10$. In each tuple set
$$
 R=A+\frac{q}{x-r},\qquad S=B+Dx-\frac{qr'}{x-r}.
$$
The following are polynomial checks after clearing denominators.
Run the certificate as a Python script with SymPy 1.14.
$$
 P(s,r(s))=m q^2,\qquad
 2P(R_s-S_x-h)=RP_s-SP_x,\qquad
 -504h_1-360h_2=103-\frac{357c}2+\frac{357c(1-c)}{2(s-c)}.
$$
In particular
$$
 \partial_s(R/Y_c)-\partial_x(S/Y_c)=h/Y_c .
$$

For either tuple define $L(s)=(2\pi i)^{-1}\oint R\,dx/Y_c$ away
from $|r(s)|=1/16$. No coefficient pole lies on the $s$-circle.
The integral of the $x$ derivative is zero by the fundamental theorem
along the closed curve. Hence $L'(s)$ is precisely the normalized
inner integral of $h/Y_c$. For $r_1$ the bound
$|r_1|\le(1/2)(5/2+3)/972<1/16$ ensures $J(h_1)=0$.

For $r_2$ the exceptional points are finite. On the circle the squared
modulus is rational in $s$ by $\overline s=1/(4s)$, and
$|r_2(1/2)|<1/16<|r_2(-1/2)|$. Near each exceptional point compare
$L$ with the same integral on $|x|=1/15$, analytic in $s$ locally.
Only the simple pole at $x=r_2(s)$ can intervene in the annulus.
Its residue $q/Y_c(s,r_2(s))$ is one of $\pm1/(i\sqrt{10})$ by the
first certificate identity and nonvanishing of $Y_c$ there. Thus
one-sided limits of $L$ differ by zero or by $\pm1/(i\sqrt{10})$,
including at tangencies. Integrating $L'$ over the arcs telescopes,
and the outer factor $1/(2\pi i)$ gives
$$
 J(h_2)\in\frac{1}{2\pi\sqrt{10}}\mathbb Z.
$$
The target therefore belongs to $(45/\pi)\mathbb Z$.

## Determining the integer

On $0\le s\le c$ we have $27a(s)\le 1/81$ and
$27|a'(s)|\le1/12$. Geometric series bounds and differentiation of
the real average give $1\le I(c)\le81/80$ and
$|I'(c)|\le(81/80)^2/12$. Thus
$$
 20<\sqrt{5/8}\left(\frac{577}{16}I(c)+\frac{5355}{64}I'(c)\right)<40.
$$
This middle expression is the target. Since $3<\pi<22/7$ the
only possible multiple is $90/\pi$.

## Finding the certificates

After the beta substitution the square root involves the cubic
$P(s,x)=s(s-c)((x+a(s))^2+4x^3)$. Seek rational functions $r$ such
that $P(s,r)$ is a constant times a square. The quadratic choice
$r_1$ came from imposing orders at zero and the rational root at $c$.
For the second, set
$$
 r=(s-1)^2 N(s)/(324s(s-d)^2),\quad \deg N\le3.
$$
Impose $N(1)=-(1-d)^2$ and $N(c)=-(9/25)c(c-d)^2$.
Sieve the remaining two coefficients and $d$ modulo small primes
by requiring the square class at each field point. The class 10
on primes congruent to 1 modulo 4 led by rational reconstruction to
$d=-3/7$. Over the rationals the class is **−10**.

For each section, cancel the double pole of $\partial_s(R/Y_c)$
with the pole part of $\partial_x(S/Y_c)$ as in the proof. The
remainder modulo the cubic determines $A,B,D$ by linear algebra.
The coefficient at infinity gives $h=A'-AK'/(2K)+D/2$ for
$K=s(s-c)$. These search steps are unnecessary for verification.
All final identities are checked independently of the search by
[clearing denominators](certificate.py).

Run `python -B certificate.py` in this directory with SymPy 1.14.0 to check the two identities by clearing denominators.
