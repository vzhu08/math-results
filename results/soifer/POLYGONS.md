# Deciding the three-chord test on a polygon

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026 · AI-assisted proof

We reserve judgment on priority. See [prior work](../../PRIOR-WORK.md#soifers-six-class).

This supplements the [classification](README.md). The input is a
positive-area convex polygon with $n$ rational vertices in
counterclockwise order, with redundant vertices removed. There are
$n(n-1)$ ordered side pairs. For each pair the question reduces to
$O(n^2)$ polynomial comparisons of degree at most four, with only
**three real variables**. In particular this is a polynomial bit-time
decision algorithm with a fixed-variable real decision procedure.
The dimension reduction and low-degree inequalities are the useful
features here. Even the original five-point definition has fixed
dimension.

## Which chords to check

In the notation of the main proof the candidate passes strict tests
at interior heights. Thus it still passes on all sufficiently close
oriented lines with the same depth parameter $s$ in their own normalized
coordinates. Indeed, for lines cutting the interior, the ends of the
chord vary continuously. To see this, use compactness for an outer
limit and the persistence of each point strictly inside the chord
under small changes of the line for an inner limit. The same applies
to the top and bottom sections since these are also interior cuts.
The coordinate change can be chosen continuously by taking its second
basis vector perpendicular to the first.

We may therefore avoid the finitely many vertex incidences and
directions parallel to polygon sides. Write the full middle chord as
$EC$ in the chosen orientation, with $E,C$ interior to distinct sides
$i,j$. A pair of points in these open sides always gives a full
chord. Parameterize their positions by $u,w\in(0,1)$. The third variable
is the depth $1<s<2$ with $s^2-s>1$.

Let $P_k$ be the vertices, $v_k=P_{k+1}-P_k$, indices taken cyclically.
The body satisfies $g_k(X)=\det(v_k,X-P_k)\ge0$ for all $k$.
Use $H=M/2$ for half the area, $U=C-E$ and $\det(U,V)=H$. Put

$$
 I_k=g_k(E),\qquad D_k=\det(v_k,U)=g_k(C)-I_k,\qquad
 e_k=\det(v_k,V).
$$

Require $D_k\ne0$. On the line $X=E+xU+yV$ the side condition is
$I_k+D_k x+e_k y\ge0$. Thus
$t_k(y)=-(I_k+e_k y)/D_k$ bounds $x$ from below when $D_k>0$
and from above when $D_k<0$. In particular $D_i>0$ and $D_j<0$.

## Polynomial comparisons

For every ordered pair $k,m$ of constraints, including repeated indices,
form

$$
 P=D_kD_m,\quad K=H\det(v_k,v_m),\quad N=I_kD_m-I_mD_k,\quad
 B=s I_kD_m+s^2(I_mD_k+K).
$$

The identity $D_k e_m-D_m e_k=K$ cancels the unspecified vector $V$.
In fact

$$
 t_m(y)-t_k(y)=\frac{N-yK}{P},\qquad
 s(t_k(-s)+s t_m(1))=-\frac{B}{P}.
$$

Use the following requirements in the indicated sign cases.

| Signs of $D_k,D_m$ | Required comparisons | Meaning |
|---|---|---|
| $+,-$ | $N<K$ and $sN+s^2 K<P$ | Positive top width and bottom width greater than $1/s$ |
| $-,-$ | $B+(s+1)P<0$ | Every upper pair satisfies $t_k(-s)+s t_m(1)>1+1/s$ |
| $+,+$ | $B+(s^2-1)P>0$ | Every lower pair satisfies $t_k(-s)+s t_m(1)<s-1/s$ |

Taking minima of upper bounds and maxima of lower bounds gives exactly
the top and bottom requirements and (1) of the main proof. The last
comparison between the two clipping lines follows from $s>\phi$.
Positive widths give interior heights since no side is parallel to $U$.
Conversely any passing generic chord meets all these inequalities.

The implementation adds redundant cuts. A vertex must lie above
height 1 and another below $-s$. The cap on the left of $EC$ has
normalized double area strictly between 1 and $3-s$. The lower
bound follows from the triangle on $EC$ reaching above height 1.
The upper bound follows since the bottom trapezoid has double
area greater than $s+1$ and the whole body has double area 4.
These comparisons can be made with determinants on the original
vertices by multiplying the bounds by $H$.

Each $D_k,I_k$ is affine in $u,w$ and all coefficients have polynomial
bit length, including the area computation. Clear positive denominators.
All variables are existential and the constraints are Boolean combinations
of strict sign tests of degree at most four. [Renegar's decision theorem](https://www.sciencedirect.com/science/article/pii/S0747717110800033)
in the [fixed-variable formulation, Theorem 2](https://shaull.github.io/pub/AOW17.pdf#page=5)
gives the stated bit bound. No performance guarantee for a particular
solver follows.

The [Python driver](allchords.py) uses real polynomial satisfiability.
For a positive result we take rational chord positions. If the returned
positions are real algebraic we can approximate with increasing precision,
since success persists in an open neighborhood. The independent
[section computation](soifer.py) then chooses its own depth and checks the
resulting five points directly. A negative result requires exclusion
of **all** the ordered pairs. A skipped or inconclusive pair leaves
the computation undecided unless another pair yields a witness.
