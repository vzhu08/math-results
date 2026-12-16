# A three-chord test for Soifer's class

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

**Proposed membership test.** The criterion below characterizes the convex figures
in which five points can be placed so that every triangle they form
has area strictly greater than one quarter of the figure's area.
For rational polygons this becomes a [three-variable decision](POLYGONS.md).

[Prior work](../../PRIOR-WORK.md#soifers-six-class) includes Karabash's construction of the class.
We reserve judgment on priority for the membership test. See the
[scope of the four Lean lemmas](CHECKS.md#formal-scope).

## The question and answer

Let $F$ be a bounded convex plane figure of positive area $M$, including
its boundary. Write $S(F)$ for the least number of points of $F$ that
forces some three to span a triangle of area at most $M/4$.
[Soifer, Problem 8.6.6](https://doi.org/10.1007/978-0-387-74652-4_8)
asks to classify the figures with $S(F)=6$. His
[Chapter 14](https://doi.org/10.1007/978-0-387-74652-4_14) explains the
need for a way to test a **given** figure. The criterion below uses
widths of parallel sections and the endpoints of two of them.
It applies to arbitrary convex bodies. For a rational polygon we also give
a finite decision procedure using just three real variables.

Put $\phi=(1+\sqrt5)/2$. Choose any oriented line through the interior,
taking the full chord in its direction as the segment from $(0,0)$ to
$(1,0)$. Use affine coordinates preserving orientation in which $F$ has
area 2. Explicitly, in the original coordinates write a point as
$E+x(C-E)+yV$, where $E,C$ are the chord ends in order and
$\det(C-E,V)=M/2$. Either choice of side as up is available by reversing
the direction. Any horizontal shear gives the same test.

**Three-chord criterion.** There must exist such an oriented chord with
$\max_F y>1$. Take $[l,r]$ as the horizontal section at $y=1$. Clip $F$
by the two lines specified by

$$
             G=F\cap\{(x,y): 1+yr\le x\le y(l-1)\}.
$$

For some depth $s$ with $\phi<s<2$ and $\min_F y<-s$, require

$$
                  s\,\operatorname{width}_G(-s)>1,
$$

where width means the length of the horizontal section, zero if empty.
Then and only then $S(F)=6$.

In particular the outer search is over oriented lines. At any one
line only two cuts and a one-dimensional test remain. If the bottom
section of $F$ is $[L,R]$ at $-s$, the actual inequality is

$$
             \min(R,s(1-l))-\max(L,1-sr)-1/s>0.                 \tag{1}
$$

The left side is strictly concave on the open depth interval, since the
right endpoint of each section is concave and the left endpoint convex.
The added term $-1/s$ makes concavity strict. A shear $x\mapsto x+by$
shifts both bottom bounds by $-bs$ and leaves the inequality unchanged.
For a polygon, the clipped width is piecewise linear, so the product
with depth can be checked by quadratic maxima. The two-dimensional
search over lines can itself be made exact, as shown below.

## Why three tight corners suffice

Write $[PQR]=\det(Q-P,R-P)$ for signed double area.
If three points are collinear the required small triangle already exists.
Otherwise a triangulation of $k$ points with $h$ on the hull has
$2k-h-2$ triangles, by Euler's formula. Six points force at least four,
so one has area at most $M/4$. Five points also force at least four
unless in convex position. Thus $S(F)=6$ is equivalent to the existence
of a strictly convex pentagon in $F$ with every vertex triangle of
double area greater than $M/2$. Label in counterclockwise order.

An *ear* is a triangle of three successive vertices, named for the
middle one. Every other triangle has a side of the pentagon and the
opposite vertex, say $ABD$ in $ABCDE$. The segment $AD$ crosses $CE$
internally, so the height of $D$ over $AB$ strictly exceeds the smaller
height of $C,E$. Hence a minimum vertex triangle is an ear, and each
non-ear strictly exceeds the minimum.

Suppose such a pentagon exists. Fix a threshold $T>M/2$ attained or
exceeded by all ten double areas. Minimize the pentagon area subject
to these weak bounds inside $F$. A minimizer exists by compactness.
More explicitly impose $[P_iP_jP_k]\ge T$ for all $i<j<k$, closed
conditions which keep every other vertex strictly to the left of each
directed side. Call an ear tight at double area $T$.

We first show that, in cyclic notation,

$$
                  \det(C-B,E-D)>0.                            \tag{2}
$$

Normalize $A=(0,0), B=(1,0), E=(0,1)$ by an affine change with positive
determinant. Write $C=(a,b), D=(c,d)$, and $t$ for the scaled threshold.
The scaled double area of the pentagon is $Q=b+c+ad-bc<4t$ because the
pentagon lies inside the original figure and $T>M/2$. Its ears in order are

$$
               1,\ b,\ Q-c-d,\ Q-b-a,\ c.
$$

Thus $0<t\le1$, $b,c\ge t$, $a<2t$ and $d<2t$. Convexity across the
diagonal $BE$ gives $a+b>1$ and $c+d>1$. Consequently
$|a-1|<b$ and $|d-1|<c$. The determinant in (2) equals
$bc-(a-1)(d-1)>0$. The argument applies after any cyclic relabeling.

If the ears at $A,B$ were both slack, move $A$ a little towards $B$.
The ear at $E$ increases by (2) in its cyclic form
$\det(E-D,B-A)>0$. The other two ears are unchanged, and all non-ears
have slack. The moved pentagon is feasible and loses area, a
contradiction. Thus slack vertices are nonadjacent. There are at most
two of them. Complete their set to a nonadjacent pair, and rotate the
labels so that pair is $C,E$. Now $A,B,D$ are tight.

In the same normalization as before this gives $t=b=1$ and
$a(d-1)=1$. Here $a>0$ by convexity along $EA$. Hence

$$
 C=(a,1),\quad D=(c,1+1/a),\quad
 \phi\le a<2,\quad 1\le c\le a-1/a.                           \tag{3}
$$

Indeed $Q=a+2<4$ and the two other ears give the bounds on $c$,
which force $a\ge\phi$.

## From a pentagon to the cut

Choose the full chord on the line from $E$ to $C$ of (3). Those two
vertices need not exhaust the chord. Return to the area-2 coordinates
of the criterion. The five vertices now have the form

$$
 A=(x,-s),\quad B=(x+w,-s),\quad C=(e+aw,0),\quad
 D=(z,s/a),\quad E=(e,0).
$$

In fact the affine change from (3) sends $(X,Y)$ to
$(x+wX+(e-x)Y,s(Y-1))$. Thus

$$
 x+az=(a+1)e+acw,\qquad e\ge0,\quad e+aw\le1,\quad sw>1.
$$

The last inequality holds since the ear at $A$ beats the quarter-area
threshold. In particular $s>1/w\ge a\ge\phi$, so $D$ lies above $y=1$.
Also $s<2$. Indeed the convex hull of the full middle chord, the bottom
segment and $D$ has double area $s(1+w)+s/a>s+2$, and fits in double
area 4.

Use the points where $AD$ and $BD$ meet height 1 to bound $l,r$.
For $u=x,x+w$ respectively, if $v$ is the intersection abscissa, then

$$
                u+sv=\frac{s+1}{a+1}(u+az).
$$

Using $L\le x$, $R\ge x+w$ and (3), we obtain

$$
\begin{aligned}
 L+sl &\le \frac{s+1}{a+1}(x+az)
       \le (s+1)(e+(a-1)w)\le (s+1)(1-w)< s-1/s,\\
 R+sr &\ge \frac{s+1}{a+1}(x+w+az)
       \ge (s+1)(e+w)\ge (s+1)w>1+1/s.
\end{aligned}
$$

Together with $R-L\ge w>1/s$ and
$s(1-l)-(1-sr)\ge s-1>1/s$, these are exactly the four comparisons
in (1). If $-s$ is the lowest support line, decrease $s$ slightly.
The strict comparisons persist by continuity of sections from inside.
For this endpoint claim, compactness bounds all limiting endpoints by
the support face, and joining each endpoint of that face to an interior
point gives the reverse bounds. In the interior continuity follows
from convexity and concavity of the endpoints.

## From the cut to five points

Pick $[x,x+1/s]$ strictly inside the clipped bottom interval. Then
$x+sr>1$ and $x+sl<s-1/s$. Since $s>\phi$ and $l<r$, there exists
$z\in(l,r)$ with $1<c=x+sz<s-1/s$. Use the points

$$
 A=(x,-s),\quad B=(x+1/s,-s),\quad C=(1,0),\quad
 D=(z,1),\quad E=(0,0).
$$

Their signed double areas are given by the following table.

| Triangle | Double area | Triangle | Double area |
|---|---|---|---|
| $ABC$ | $1$ | $ADE$ | $c$ |
| $ABD$ | $1+1/s$ | $BCD$ | $1+s-1/s-c$ |
| $ABE$ | $1$ | $BCE$ | $s$ |
| $ACD$ | $1+s-c$ | $BDE$ | $c+1/s$ |
| $ACE$ | $s$ | $CDE$ | $1$ |

All are at least 1. The points $A,B,D$ lie in the interior of $F$
because they lie strictly between section endpoints at interior heights.
Thus a small vertical stretch of the five points about $y=0$ keeps
them in $F$ while fixing $C,E$. It multiplies all ten areas by the
same factor greater than 1. The new pentagon proves $S(F)=6$.

The test also works on the closure if a bounded convex figure omits
part of its boundary. A successful strict configuration can be contracted
slightly toward an interior point, preserving all strict inequalities.
An area-zero convex figure cannot have $S(F)=6$.

## Why a negative answer has value five

For completeness, here is the four-point lower bound used by the
program. See [Soifer, Problems 8.5.3 and 8.5.5](https://doi.org/10.1007/978-0-387-74652-4_8)
for the lower bound and the Fulton–Stein parallelogram theorem. In a
triangle use its vertices and centroid. Each of the four triangles
has area at least $M/3$.

Otherwise choose horizontal coordinates, avoiding the two diagonal
directions if $F$ is a quadrilateral. Let $f(y)$ be the length of the
horizontal section. Let $K$ consist of all pairs $(w,h)\ge(0,0)$ such
that $F$ contains two horizontal segments of length $w$ separated
vertically by $h$. Allow coincident segments and points. This set is
compact, and interpolating corresponding endpoints makes it convex.
At fixed $w$ the admissible heights range from zero to the length of
the interval where $f(y)\ge w$ within the vertical projection of $F$.
By integrating in either order, $|K|=\int f(y)\,dy=M$.

Maximize $wh$ on $K$ at $(a,b)$, with both positive. Along every
segment from $(a,b)$ into $K$, the derivative there is nonpositive,
so $w/a+h/b\le2$ on $K$. This puts $K$ in a triangle of area $2ab$.
Equality of areas forces equality of these compact convex bodies.
Then maximum width and total height are $2a,2b$. The hull of a longest
horizontal chord and any topmost and bottommost points of $F$ would
itself have area $(2a)(2b)/2=M$. It would be all of $F$, a triangle
or a quadrilateral with horizontal diagonal. Both are excluded.
Consequently $ab>M/2$, and the two segments give a parallelogram
whose four vertex triangles all have area $ab/2>M/4$. This proves
$S(F)\ge5$.

## Executable form

[The fixed-line algorithm](soifer.py) takes a rational polygon, a
nonzero direction $u$ and the line $\det(u,X)=b$. All calculations,
including comparisons at $\phi$, are exact. It returns five rational
points checked against all polygon sides and all ten triangles, or
reports that this line fails. For illustration, with $u=(1,0)$ and
$b=1$ it detects every member of (3) with rational parameters. To see
this, the original vertices already form a strict witness with the
stated three equal ears, so the forward argument applies to them.

Simply testing the vertices of a pentagon would fail. Take
$A=(-1/5,0), B=(1,0), C=(5/3,1), D=(1,8/5), E=(0,1)$.
The total double area is $58/15$ and the ear at $E$ has double
area $22/25<29/30$. Yet replacing $A$ by $(0,0)$ gives (3) with
$a=5/3,c=1$, with minimum double area $1>29/30$. The line $EC$
also gives a successful test.

[The polygon decision procedure](POLYGONS.md) explains how to check
the whole family of lines without a direction grid. That distinction
matters for negative answers. The [implementation](allchords.py)
handles rational polygons with counterclockwise vertices and no
redundant collinear vertices. A timed-out solver query cannot certify
a negative result. See [verification and scope](CHECKS.md).

Vincent Zhu directed the research. An OpenAI Codex search agent found
the question and proposed minimal ears and a three-section reduction.
The lead AI derived the fixed-height clipping criterion, developed
the decision procedure, wrote the proof and implemented the checks.
A fresh AI reviewer checked the argument and suggested including the
four-point lower bound via segment interpolation.
