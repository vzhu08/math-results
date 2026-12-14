# The two color bases and a Bessel bound

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

**Version 2 · Written argument.** Part of [the proposed proof](CONJECTURE-A.md)
for [Eulerian orientations](README.md).

Use [the pressure estimate and port notation](PRESSURE.md).
Let $d=2r\ge4$ be fixed. Pair the ports independently and uniformly
at each vertex of a $d$-regular pseudograph $G$. Include loops with
two distinct ports. For the resulting circuits let

$$
F_G(x)=\mathbb E\prod_C(1+x^{|C|}).
$$

Here $|C|$ counts edges, with no simplification of repeated vertices.
This is a generating function for marking any subset of the circuits.

**Theorem.** Along any locally tree-like sequence of order $n$ tending
to infinity, for every fixed real $s\ge0$,

$$
\limsup \frac{F_G(e^{-4s/(dn)})}{F_G(1)}
\le e^{-s} I_0(s),\qquad
I_0(s)=\frac1\pi\int_0^\pi e^{s\cos t}\,dt. \tag{1}
$$

Thus we can estimate the full count from below using a count in
which marking a long circuit is penalized. No expansion condition is
needed.

## A finite identity

Color the ports of marked circuits red and the others blue.
For a fixed edge coloring the probability that every vertex pairing
preserves the colors equals the product of its local probabilities.
For red degree $2J$ this probability is
$\binom rJ/\binom{2r}{2J}$, by counting the ways to select $J$ pairs
out of $r$ or $2J$ ports out of $2r$. It vanishes for odd red degree.
These are precisely the weights of $T=(x^2+y^2)^r$. Thus
$F_G(1)=Z_G(T,I)$. Use the matrices

$$
D(s)=\mathrm{diag}(e^{2s/(dn)},e^{-2s/(dn)}),\qquad
H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},
\qquad B(s)=H D(s) H.
$$

Since $T$ is orthogonally invariant,

$$
f_n(s):=\frac{Z_G(T,D(s))}{Z_G(T,I)}
=\frac{Z_G(T,B(s))}{Z_G(T,I)}
=\mathbb E_0 e^{sX}
=e^s\frac{F_G(e^{-4s/(dn)})}{F_G(1)}.
$$

Indeed an edge contributes its two endpoint signs in the diagonal
basis. With $k$ red edges out of $dn/2$, $X=1-4k/(dn)$.
Let $\mathbb E_D,\mathbb E_B$ refer to probability proportional to
the weights in the two numerators at the same $s>0$.

First,

$$
\mathbb E_D M+\mathbb E_B M=\tfrac12. \tag{2}
$$

To multiply the weight by $M_v$ at a chosen vertex, replace its tensor
by $U=2x^2y^2(x^2+y^2)^{r-2}$. Direct substitution gives
$U(Hv)=T(v)/2-U(v)$, so the two insertion expectations at that
vertex sum to $1/2$. Now average over the vertices.

Second,

$$
\mathbb E_D X^2=\frac{f_n''(s)}{f_n(s)},\qquad
\mathbb E_B X^2=\frac{2\coth(2s/(dn))}{dn}\frac{f_n'(s)}{f_n(s)}. \tag{3}
$$

The first follows from diagonal tilting. For the second, give each
port its factor in $\exp(tX)$ in the $B$ basis. This makes the
edge matrix $D(t/2) B(s) D(t/2)$. It is symmetric positive definite,
has determinant one and has eigenvalues $e^{\pm 2u/(dn)}$, where

$$
\cosh(2u/(dn))=\cosh(2s/(dn))\cosh(2t/(dn)).
$$

Take the branch with $u(0)=s$. Orthogonal diagonalization shows
$\mathbb E_B e^{tX}=f_n(u(t))/f_n(s)$. Twice differentiating at zero
gives $u'(0)=0$, $u''(0)=2\coth(2s/(dn))/(dn)$, proving (3).

## Passing to the limit

The pressure estimate (1) of [the companion proof](PRESSURE.md)
applies under $\mathbb E_B$ after dividing the edge matrix by
$\cosh(2s/(dn))$, since the resulting off-diagonal entry is
$\tanh(2s/(dn))$. It also applies under $\mathbb E_D$ by bounded
change of density from $\mathbb E_0$ for fixed $s$. Adding the
two estimates and using (2) gives

$$
\mathbb E_D X^2+\mathbb E_B X^2\le1+o(1).
$$

Select any weakly convergent subsequence of the laws of $X$ under
$\mathbb E_0$, using compactness of $[-1,1]$. Its limiting moment
generating function $f$ inherits convergence of all fixed derivatives
by boundedness on that interval. Consequently (3) yields

$$
f''(s)+f'(s)/s\le f(s)\quad(s>0),\qquad
f(0)=1,\quad f'(0)=0,
$$

where the last equality is by color exchange. Multiplying by $s$
and integrating twice gives $f\le 1+\mathcal K f$ with

$$
(\mathcal K g)(s)=\int_0^s\frac1u\int_0^u t g(t)\,dt\,du .
$$

This positive operator sends $s^{2k}$ to $s^{2k+2}/(2k+2)^2$.
Iterate the inequality. On $[0,s]$ the remainder after $m$ steps
is bounded by $e^s s^{2m}/(4^m(m!)^2)$, tending to zero. Thus
$f(s)\le\sum_{k\ge0}s^{2k}/(4^k(k!)^2)=I_0(s)$, the last identity
by integrating the exponential series. This proves (1), since every
subsequence has a further subsequence to which the argument applies.

We will use $e^{-s} I_0(s)\sim(2\pi s)^{-1/2}$ as $s\to\infty$.
This follows by setting $t=u/\sqrt s$ in the integral and using
$1-\cos t\ge2t^2/\pi^2$ on $[0,\pi]$ for dominated convergence.
This last limit is taken **after** the graph size tends to infinity.
