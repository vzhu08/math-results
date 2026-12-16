# Two prescribed diagonal limits for squares of cubes

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the construction, argument and checks. A second AI session suggested using chords to vary one pair and a third reviewed the proof. [Prior work](../../PRIOR-WORK.md#cube-diagonals) · [Example checker](cube_square.py) · [Opposite roots](CENTER.md) · [Small roots](DIAGONALS.md)

This is a partial
result for [Boyer's small enigma 4b](https://plus.maths.org/comment/8496).
The required exact integer magic square of order six remains unresolved.

**Theorem.** For each real $0<\theta<1$ there are six by six arrays
of 36 distinct positive rational cubes with every row and column
summing to **six**, and the two diagonal sums tending to
$12\theta$ and $12(1-\theta)$. Their sum is exactly 12. For
$\theta=1/2$ we can simultaneously make **all 36 roots tend to 1**.

Clearing denominators gives distinct positive integer cubes with
arbitrarily small relative spread and arbitrarily small relative
diagonal errors. The common integer line sum can grow, so this gives
no absolute error bound below one in integers.

## An array and its exact remaining equation

Choose positive rational triples $a,b$ with
$\sum a_i^3=\sum b_i^3=A$ and positive pairs
$(v_i,w_i)$ with $v_i^3+w_i^3=B$ for $i=0,1,2$.
For $i,j=0,1,2$ put $k=i+j\bmod 3$. Use these **roots** in rows
$i,5-i$ and columns $j,5-j$ in the order shown, with zero-based
indices, then cube each entry.
$$
\begin{pmatrix}
 a_k v_i & b_k w_i\\
 a_k w_i & b_k v_i
\end{pmatrix}
$$
Each row sums to $AB$ by the triple identities and each column to
$AB$ by pairing opposite rows. The main diagonal has sum
$\sum_i (a_{2i}^3+b_{2i}^3)v_i^3$ with indices modulo three.
Since $i\mapsto2i$ permutes the indices, the other diagonal has the
complementary sum in $2AB$. Exact equality therefore requires just
$$
 \sum_i (a_{2i}^3+b_{2i}^3)(v_i^3-w_i^3)=0. \tag{1}
$$
Distinctness requires all cross-products of the two lists of six
roots to differ.

## An elementary density argument

If $C>0$ has a rational representation $x^3+y^3=C$ with $xy\ne0$
and $x\ne y$, the rational points are dense in the entire real
curve. We include the details since the initial representation can
have a negative entry.

First iterate the tangent construction
$$
 (x,y)\longmapsto
 \left(\frac{x(x^3+2y^3)}{x^3-y^3},
       \frac{-y(2x^3+y^3)}{x^3-y^3}\right).
$$
Direct cubing verifies the identity. Write the ratio $x:y$ as
coprime integers $r:s$, with $M=\max(|r|,|s|)\ge2$.
The new integer numerators $r(r^3+2s^3)$ and $-s(2r^3+s^3)$
have gcd at most three, by coprimality and taking linear combinations
of the two parenthesized factors. Neither is zero. Take $|r|=M$ by
symmetry. For opposite signs put $t=|s/r|$. If $t\le1/2$ the first
absolute numerator is at least $3M^4/4$, and otherwise the second
is $M^4t(2-t^3)\ge M^4/2$. For equal signs the first is at least
$M^4$. Thus the reduced height is at least $M^4/6>M$, giving
infinitely many rational points.

Set $K=432C^2$ and use the reversible coordinates
$$
 X=\frac{12C}{x+y},\qquad Y=\frac{36C(x-y)}{x+y},\qquad
 Y^2=X^3-K,\qquad (x,y)=\frac{(36C+Y,36C-Y)}{6X}.
$$
For two points $(X,Y),(L,H)$ with $X\ne L$ set
$m=(H-Y)/(L-X)$. Substitution of the line gives another point
$$
 X'=m^2-X-L,\qquad Y'=m(X-X')-Y .
$$
There are rational points with $L$ arbitrarily large. Otherwise take
distinct rational points converging to one finite point and reflect
one point of each close pair in the horizontal axis. Choose distinct
horizontal coordinates. The absolute chord slopes are then
$(X^2+XL+L^2)/|H-Y|$ using the original ordinates. They tend to
infinity since $X,L\ge K^{1/3}>0$, a contradiction.

Let $E$ be the closure of the rational points' $Y$ coordinates.
For $Y\in E$ take $X=(Y^2+K)^{1/3}$. The chord with a fixed rational
point $(L,H)$ for $L>X$ has $Y'\in E$ by continuity. Write
$h=\operatorname{sign}(H)/\sqrt L$, so $H=h^{-3}\sqrt{1-Kh^6}$.
Expanding the displayed formulas gives
$$
 X'=X-2Yh+3X^2h^2+O(h^3),\qquad
 Y'=Y-3X^2h+O(h^2).
$$
As either sign of $H$ is available, each point of $E$ has points of
$E$ arbitrarily close on both sides. A nonempty closed subset with
this property is the entire line, by the finite endpoints of any
complementary interval. This proves density.

## Holding the line sum fixed

Take $B=9=1^3+2^3$ and $A=2/3$. The six multipliers can be chosen in
three rational pairs as close as desired to
$((9\theta)^{1/3},(9(1-\theta))^{1/3})$.
To get the two triples, start with $3^3+(-2)^3+(-1)^3=18$.
Apply density to the first two entries, retaining their sum of cubes
19 and making the first close to $6^{1/3}$ and the second positive.
Next apply density to the last two. Their sum of cubes is close to
12 and positive, and their signs differ. Make both near $6^{1/3}$.
Dividing all three roots by three gives the desired sum $2/3$.
Choose twice to obtain six distinct roots. At each choice one can
avoid finitely many individual values and equalities with the other
member of a pair, since they each remove finitely many points.

With these triples fixed, choose the three multiplier pairs in turn.
A collision of products fixes a multiplier or fixes the ratio of
the two new multipliers, again excluding finitely many points.
The construction now gives the asserted limits since $AB=6$ and
$(6^{1/3}/3)(9/2)^{1/3}=1$.

## An integer example

Run `python -B cube_square.py` with Python 3.8 or later. The program
checks tangent identities and prints 36 distinct positive integer
roots. Their cubes have common row and column sum 212858059947236496.
The diagonals sum to 212858059944135951 and 212858059950337041.
The relative error on either diagonal is below $2\cdot10^{-11}$,
but each misses by **3100545**. This example came from testing pairs
of equal triple sums against three representations of one sum of
two cubes. No optimality claim. The proof is written, without Lean
verification.
