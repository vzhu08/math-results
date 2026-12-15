# Reconstructing the corner test from the three shifts

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Study index](../../VERIFY.md#december-15-studies)

Independent arithmetic check of [Part III](CORNER.md) on
15 December 2026. The same six bounds follow without differentiating
any of the reflection coefficients, computing a residue at a pole,
or using the formula for the residual in the arithmetic. This check
still uses the **existence** of a field with localized residual, proved
in [Part I](README.md), and does not certify the analytic inversion.

Use Python 3.12 with python-flint 0.8 and assertions enabled.

~~~text
python -B shifts.py
~~~

[Code](shifts.py) uses real balls at 512 bits, including the
[default bounded solves](https://python-flint.readthedocs.io/en/latest/arb_mat.html#flint.arb_mat.solve).
Write $a=1/b(1,1)$ and $t=t_*$. The coefficient $P$ of Part II has form
$$
 P(i,j)=ij(i+j)+U(i,j)+a^i V(i,j)+a^j W(i,j)
$$
with $U,V,W$ of total degree at most two. Indeed the two boundary
amplitudes have a zero at the base point. The top-degree part of the
bulk comes solely from the constant signed amplitudes and the cubic
Taylor terms of the powers. For $x=1+s$ the alternating sum at those
constant amplitudes is
$x^{i+j}-x^i-x^j+x^{-i}+x^{-j}-x^{-i-j}$, with cubic coefficient
$ij(i+j)$. This leaves 18 unknowns in the binomial basis. The code
absorbs $2ij$ in the unknowns by using twice the sum of the two
mixed binomials of degree three for the fixed part.

## Recovering 18 coefficients

In the following characteristic polynomials the variable $E$ shifts
forward by one. Set $d=-1$ for $G$, $d=1$ for $H$, and put
$Q_c(E)=E^2+dtcE-d(tc)^2$. Use the recurrences
$$
 p_i=E(E-a)^3 Q_1^4 Q_a^3,\qquad
 p_j=E(E-a)^3 Q_1,\qquad p=E(E-a)^3(E-1)^4.
$$
The adjusted field $P-w$ satisfies $p$ in both indices. The adjusted
residual $L_*(P-w)$ satisfies $p_i,p_j$ in the respective indices,
as does $L_*P$.

To check this last assertion start on a basis term
$X^iY^j\binom ik\binom jl$. The first shift sums without truncation
using the coefficients through degree $k$ of $r(tX(1+s))$ and the
binomial addition rule. The third direction multiplies the ordinary
generating function in $j$ by $r(tv)$, adding only the factor $Q_1$.
For the second direction the term at distance $b\le i$ uses
$\binom{j+b}l=\sum_c\binom j{l-c}\binom bc$.
Thus in the generating function in $i$ the corresponding convolution
multiplies the input factor by $[s^c]r(tYu(1+s))$, adding at most
$Q_Y^{l+1}$. Here $l\le3$ if $Y=1$ and $l\le2$ if $Y=a$.
These are proper fractions after including the original binomial
factor. The possible unit root of multiplicity four can be removed
in each coordinate since $L_*P$ decreases exponentially and all the
other roots are strictly inside the disk. The extra zero roots cover
the adjustment for $G$, supported at $i=0$ with generating function
$(1+v)(1-r(tv))/2$ for $L_*w$, whose numerator has degree at most two.

Evaluate these residual recurrences at the 18 pairs specified by
the row indices in the script. All use the actual shifts on the
unadjusted field. Both determinants exclude zero. Since a solution
exists, the resulting enclosures necessarily contain its coefficients.

## Summing without truncation

For a recurrence $q$ let $T_q$ be the companion matrix acting on a
column of consecutive values. Given two recurrences $p,q$ with $q$
strictly stable and $p$ having no root outside the closed disk, let
$C(p,q)$ be the matrix pairing initial vectors to the infinite sum
of pointwise products. If $F$ is the generating function of the first
sequence, its row against the second is $e_0^T F(T_q)$. For $p$ of
degree $h$, write $D(z)=z^h p(1/z)$. The generating function of the
sequence with initial unit vector $e_i$ has numerator
$\sum_{j=i}^{h-1} D_{j-i} z^j$ over $D(z)$, by the recurrence.
This gives the rows in the code. Apply once in each coordinate.
For the sum over a first-index tail, first multiply the initial
rectangle on the left by $(I-T_{p_i})^{-1}$.

I obtained the intervals in Part III in both cases. The two arithmetic
methods share the original model and the localization proof. See the [formal scope](README.md#verification).
