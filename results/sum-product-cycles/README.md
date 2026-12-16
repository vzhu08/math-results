# Six cycles cannot carry a balanced sum-product square

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Results](../README.md) · [Prior work](../../PRIOR-WORK.md#balanced-cycles) · [Checker](cycles.py)

An independent AI review reproduced the counts and the polynomial tests.

AI derived the reduction and wrote the exact arithmetic check. This is
a restricted nonexistence result for [Boyer's enigma 6a](https://plus.maths.org/comment/8496).
It leaves the general problem open.

## Claim

Take distinct positive real labels $a,b,c$ and six pairs
$(U_i,V_i)$ of positive real numbers. Use all
36 numbers

$$
 aU_i,\ bU_i,\ cU_i,\ aV_i,\ bV_i,\ cV_i \quad(0\le i<6).
$$

We require all entries distinct. In every row, column and long diagonal,
require that for **each** $i$ the number of terms involving $U_i$
equals that involving $V_i$. Under these hypotheses no arrangement
has a common sum and a common product on all fourteen lines.

Pair products $U_iV_i$ are free to differ. Labels may be
multiplicatively dependent. For example, each line could in principle
use different counts of $1,2,4$ while keeping their product fixed.
The balance by index is an extra hypothesis. The argument does not
rule out arbitrary factorizations.

## Cycle layouts

Use each cell as an edge between its row and column. The six edges
of index $i$ form a simple even graph with alternating types at each
vertex (equal counts of each type). Decompose into cycles. A cycle
has length at least four, so there can only be one cycle of length six.
Its edges alternate $U_i,V_i$. Conversely, such cycles guarantee row
and column balance. A diagonal meets a cycle in at most three cells,
and hence in zero or two if balanced. Two disjoint edges of opposite
types in this cycle must be opposite edges.

Use the main diagonal to label three cycles. Permute rows and columns
together so that its three pairs of row indices are $01,23,45$. The
other diagonal now corresponds to a fixed-point-free involution.
Indeed if $R(j)=5-j$ and the permutation is $p$, its cells are
$(p(j),p(R(j)))$, the graph of $p R p^{-1}$. The same holds for
every further relabeling used below. Trying all such involutions
after reducing the first three cycles therefore loses no cases. For
a pair $i,j$, the cycle through $(i,i),(j,j)$ has four further cells

$$
 (i,z),\ (j,z),\ (k,i),\ (k,j),\qquad k,z\notin\{i,j\}.
$$

Indeed the two chosen edges are opposite and each pair of their
endpoints on the same side needs a common neighbor on the other side.
Choose the three cycles disjointly, up to the 48 simultaneous
permutations preserving this partition. This gives four representatives.
Every other cycle is a three-by-three square minus a perfect matching.
For sorted rows $i,j,k$ choose an ordered triple of distinct columns
$x,y,z$. Use $(i,x),(i,z),(j,z),(j,y),(k,y),(k,x)$, which omits
columns $y,x,z$ in the three rows and realizes every matching once.
Cover the remaining cells by three more cycles, taking the first
uncovered cell on each next cycle. Try every involution of the indicated
type, requiring equal counts from the two alternating classes within
**each** cycle. Merely requiring even intersection size here would include invalid choices. Six layouts
remain, including the second diagonal. Within each cycle choose
either alternating class for $U_i$, since one can always
interchange the names $U_i,V_i$.

## Eliminating the pair products

Order the labels. Let $r=\log(b/a)>0,\ s=\log(c/b)>0$. Form
the fourteen-by-six matrix $N$ with $N_{ji}=1$ if line $j$ uses
cycle $i$ and zero otherwise. Every row sum is three. For the six
layouts the first six rows give an invertible matrix $N_0$. Write
$N_1$ for the remaining eight rows. Set

$$
 E=[-N_1 N_0^{-1}\mid I_8]
$$

and clear denominators by a common positive multiplier. This kills
$N$ and hence the vector of ones.

Let $A,C$ be the fourteen counts of the smallest and largest label
respectively. The logarithms of the line products form the vector

$$
 N(\log(U_iV_i))_i+6\log(b)\mathbf{1}-rA+sC .
$$

Thus $rEA=sEC$. A set of cells carrying one label must take one cell
from each of twelve triples, one for each $U_i$ and $V_i$. For each
layout enumerate the $3^{12}$ sets, computing the image of the count
vector under $E$. All are nonzero. Group these integer images by
dividing by their positive gcd, keeping signs. Test every disjoint
pair within each group, since the middle label must occupy the
remaining cells.

There are 374 unordered pairs per layout. In every one the two gcds
are **equal**, forcing $r=s$. Dividing the labels by the first,
we can use $1,t,t^2$. The unordered pair is sufficient since
reversing the labels replaces $t$ by $1/t$ and rescales the array.
We test all positive real $t\ne1$.

For a retained assignment write $d$ for the line sums of the label
exponents $0,1,2$. Solve $Nw=6\mathbf{1}-d$ on the first six lines.
The checker verifies all fourteen equations and integrality of $w$.
Then $U_i V_i$ must be proportional to $t^{w_i}$ by injectivity of
$N$ and its constant row sum. Subtract the smallest $w_i$ from
all six, which leaves this proportionality unchanged.

## Testing the line sums

Write the line sums as linear forms in the twelve factors ordered
$U_0,V_0,\ldots,U_5,V_5$. Subtract the first row sum from the other
thirteen and drop the sixth column equation, redundant by equality
of the two grand totals. The resulting matrix is
$M=A_0+t A_1+t^2 A_2$ with integer entries in each $A_i$.

**Regular case.** Put $f=\det M$ and $v=\operatorname{adj}(M)b_0$
for the fixed vector with entries $2^i+1$, $0\le i<12$. For any
solution, $f(t)=0$ and $v(t)$ is either zero or proportional to the
solution vector. Indeed at rank eleven the kernel is one-dimensional,
and at smaller rank the adjugate vanishes. Thus all five polynomials

$$
 t^{w_0}v_{2i}v_{2i+1}-t^{w_i}v_0v_1,\qquad 1\le i\le5,
$$

also vanish. In 2,238 cases $f$ is nonzero. After taking the gcd of
all six polynomials and removing factors $t$ and $t-1$, the checker
counts zero positive real roots.

For this check $f$ has degree at most 24 and each entry of $v$
degree at most 22. At the integers 2 through 26 the checker uses
fraction-free elimination, recording row-swap signs. Each matrix
in this step is invertible. It computes $v$ by solving
$Mv=fb_0$ and verifies the identity directly. The checker reconstructs
all polynomials by Newton interpolation with a common factor $24!$,
which does not change the root test.

**Singular case.** Six determinants vanish identically, with all
$w_i=0$. In each case choose ten rows and ten columns giving a
nonzero minor at $t=3$. Its determinant has no permitted real root.
Use Cramer's rule in these ten rows to express all variables, up to
common scale, as linear forms in two free coordinates $p,q$. Each
equation $U_iV_i-U_0V_0=0$ gives one linear equation in
$(p^2,pq,q^2)$. Three of the five equations already have a determinant
nonzero at three with no permitted real root. They force $p=q=0$,
which is impossible.

For the singular case the checker expands both $g(1+x)$ and
$(1+x)^{\deg g}g(1/(1+x))$ for each determinant $g$ used to
exclude a root. Each expansion is nonzero and its nonzero
coefficients all have one sign. With $x>0$ these tests cover
$t>1$ and $0<t<1$ respectively.

## Check

Run `python -B cycles.py` in this directory with CPython 3.12 and
SymPy 1.14.0, assertions enabled. Expect six layouts, 2,238 regular
cases and six singular cases. Calculations use integers, rational
numbers and polynomials, including exact real-root counting. There
is no height cutoff or numerical rank tolerance. This is a written
reduction with a computer-assisted proof, without Lean verification.
