# Counting exceptional recurrences on a short arc

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the squared-logarithm bound on normalized exceptions is new.
See the [dated comparison](../../PRIOR-WORK.md#small-terms-with-nonreal-roots).

Use [GROWTH](GROWTH.md) and increase its absolute constant $C$
as needed. We prove

$$
\#\{(n,y,s):B\le X,\ y=A^2/B,\ s=qA/B,\
 n\ge C\log(2h(q)),\ |u_n|\le R^{2n/3}\}
 \ll (1+\log X)^2 .
$$

This is simultaneous in the reduced slopes. For a fixed $q$
one recovers $A=q y/s$ and $B=q^2 y/s^2$. In particular the
same estimate holds for the actual coefficient pairs for that
start. Counting the normalized pairs is important when varying
the starts because of the rescaling $(A,B,q)\mapsto(dA,d^2B,dq)$.

The idea is the [determinant method](https://arxiv.org/abs/2312.12890)
followed by interpolation with widely spaced exponents. The
degree of the recurrence grows, and the points satisfy only
an approximate equation. A fixed number of frequencies will
suffice even in this situation.

## A sparse parametrization

Work in a range $Y\le R\le Y^2$ with $Y$ large and fix $k=n-1$.
We may assume $h\le R^{1/5}$, $k\ll\log Y$ and $k$ larger than
any chosen absolute constant. We have $0<y<4$, $|s|\le2$,
and $y,s$ have a common denominator $BP\le Y^5$.
With $w=z^k$ the identities above give

$$
y=(1+z)^2/z,\qquad
|(1+z)(1-w)-s(1-zw)|\le4Y^{-n/3}.
\tag{1}
$$

Indeed the expression in absolute value is $1+z$ times the
right side of the Binet identity in GROWTH. Moreover

$$
|1-w|\le O(R^{-4/5})|1-z|+2 R^{-n/3},
$$

by subtracting 1 from $\gamma_q$. Since $|1-z|\ge1/R$,
we get $|1-zw|\ge1/(2R)\ge Y^{-3}$. Also $z$ is within
$Y^{-1/2}$ of some $k$th root of unity. Fix this root $\zeta$.
We show the number of pairs $(y,s)$ on the resulting arc is
bounded by an absolute constant.

Two different pairs must have different $y$. For a given $y$,
the two choices for $z$ are conjugate and (1) makes $s$ within
$4Y^{3-n/3}$ of the same real part in either case. The spacing
of distinct $s$ is at least $Y^{-10}$. Distinct $y$ have the
same spacing bound, and $y=z+2+1/z$ implies

$$
|z_i-z_j|\ge \tfrac12 Y^{-10}
\tag{2}
$$

for any points chosen to represent distinct pairs.

## Determinants on the arc

For any fixed $t$ and distinct nonnegative exponents
$e_1<\cdots<e_t\ll\log Y$, let $V=\prod_{i<j}(z_j-z_i)$
on $t$ distinct points of the arc. Uniformly there,

$$
\tfrac12|V|\le |\det(z_i^{e_j})|\le (\log Y)^{O_t(1)} |V|
\tag{3}
$$

for sufficiently large $Y$. To see this, replace row $i$
by the divided differences at $z_1,\ldots,z_i$ of order $i-1$.
The new determinant is the old one divided by $V$. Column $j$
in the new row is the complete homogeneous polynomial of degree
$e_j-i+1$ in those $i$ arguments, zero for negative degree.
This follows by induction on $i$, or by taking the coefficient
of $T^{e_j}$ in $T^{i-1}/\prod_{r\le i}(1-z_r T)$.
There are $\binom{e_j}{i-1}$ monomials, each of modulus one.
Changing every argument to $\zeta$ alters the determinant by
$O_t(Y^{-1/2}(\log Y)^{O_t(1)})$. At that point its modulus
equals $|\det(\binom{e_j}{i-1})|$, a positive integer by
the Vandermonde identity for polynomials of successive degrees.
This proves (3), including for minors with fewer exponents.

## An auxiliary polynomial

Take $D=64$, $m=(D+1)(D+2)/2=2145$. On any $m$ distinct pairs
form the matrix with columns $y^i s^j$ for $i+j\le D$.
Multiply each row by $z^D(1-zw)^D$. If the determinant is
nonzero its new magnitude is at least $Y^{-8Dm}$ by rational
denominators and the lower bound for $|1-zw|$.

But by (1) the new entries, up to errors $O_D(Y^{-n/3})$, are

$$
G_{ij}(z,w)=z^{D-i}(1+z)^{2i+j}(1-w)^j(1-zw)^{D-j}.
\tag{4}
$$

These are fixed polynomials of bidegree at most $(3D,D)$.
On substituting $w=z^k$ and expanding the determinant in
monomials, (3) bounds it by

$$
(\log Y)^{O_D(1)}Y^{-m(m-1)/4}+O_D(Y^{-n/3}).
$$

Terms with repeated exponents vanish. We have $(m-1)/4>8D$,
and $n/3>8Dm+1$ on increasing $C$. This contradicts the
lower bound. Thus a single polynomial $F(y,s)$ of degree
at most $D$ vanishes on all the pairs. Normalize its maximum
absolute coefficient to 1.

## Why approximation still limits the intersection

Replace $y^i s^j$ in $F$ by (4) to obtain $G(z,w)$. This
linear map on coefficients is injective. Over $\mathbb C(z)$
the function $(1+z)(1-w)/(1-zw)$ is nonconstant in $w$, while
$(1+z)^2/z$ is nonconstant in $z$. Hence the two rational
functions are algebraically independent, and the common
multiplier is nonzero. Since the map is fixed, some coefficient
has absolute value at least a fixed $c_D>0$. One can take a
bound from any full-rank integer minor.

As $k>3D$, all $(3D+1)(D+1)=N$ possible exponents $a+kb$
are distinct. Thus $G(z,z^k)$ retains that coefficient.
At every representative $z$ its value has magnitude at most
$O_D(Y^{-n/3})$. Given $N$ representatives, invert the
evaluation matrix using (3) for its determinant and cofactors.
All but the $N-1$ differences involving one point cancel in the
Vandermonde quotient. By (2) each inverse entry is at most

$$
(\log Y)^{O_D(1)}(2Y^{10})^{N-1}.
$$

Since $n/3>10N+1$ on increasing $C$, all coefficients would be
$o(1)$, a contradiction. Thus there are fewer than $N$ pairs
per arc.

Finally sum over $k\ll\log Y$ and its $k$ arcs. This costs
$O((\log Y)^2)$. Taking $Y=X^{1/4}, X^{1/8},\ldots$ gives
a geometric sum of the same order up to $R\le\sqrt X$.
Below the fixed cutoff there are only boundedly many possibilities
by the height and index restrictions.

The argument gives a sparse set of possible failures. It cannot
exclude one isolated point on each of a sequence of different
arcs. The determinant and interpolation bounds are written proofs.
