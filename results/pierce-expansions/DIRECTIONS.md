# Counting projected directions in the Pierce problem

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

We retain the window estimates of [the base note](README.md), and the fixed-coordinate correction, curvature lemma and line-tube estimate of [the curvature supplement](CURVATURE.md). This is a mathematical argument with no claim of full formalization.

**Theorem.** For every $\epsilon>0$ we have
$$
 P(a,b)\ll_\epsilon a^{19/65+\epsilon}
 \qquad(0<b<a).
$$
The exponent is $0.29230769\ldots$. In this estimate the exceptional term of the base note controls. For ordinary patterns we count the direction of the longer relation vector modulo the shorter one. When many such directions gather near a line, the associated rank-three lattice must have low covolume. We count the low-covolume lattices globally.

### 1. Ranges

Write $t_0=19/65$ and consider $t\ge t_0$. All the reductions of the base note up to (11) remain valid with this threshold. Indeed $7t_0>2$ and both exponents following (6) are negative for $z\le1/100$. In the range $z\ge1/100$, $5-17t-3z$ at $t=t_0$ is **positive** for some $z$ close to $1/100$, so one must make a change to the outer-range argument. Use (5) to exclude line components at the selected starts in that range as well. Estimate (5) follows directly from the drop and quotient bounds and does not require $z<1/100$. It suffices to count just the selected starts, which comprise a positive fraction of the window. With all the patterns counted by D Proposition 7.9 and all exceptional patterns by the first half of D Lemma 8.6, (3) with $m=n=1$ and the exceptional estimate off lines give, writing $\mathcal B=\max(H,S,Y)$,
$$
 T\ll a^{o(1)}\left( X^5\mathcal B^{1/17} + X^4 H^{1/2}\right).
$$
At $t=t_0,z=1/100$ both exponents are strictly below $t_0$ and they decrease with either variable. This handles the outer range.

For $3/1000\le z<1/100$ use (11) of the base note with $m=n=1$. The regular exponent at $t_0,3/1000$ is below $0.2920$, and the exceptional term has exponent $\le t_0+o(1)$ throughout. We need only the range
$$
 -o(1)\le z<3/1000 .
$$
Put $\tau=C_0\delta^{-11}/H$ and $K=\sqrt{\tau\delta^{-7}}$. Write
$$
 x=3-10t-2z,\quad B_*=\max(1-3t,6-20t-5z),\quad
 w=-1+3t+12z,\quad k=(-1+3t+19z)/2.
$$
Thus $X\asymp a^x$, $\mathcal B\ll a^{B_*}$, $\tau\ll a^{w+o(1)}$, and $K\ll a^{k+o(1)}$. We use only
$$
 \delta^{-13}/H=o(1),\qquad \tau X=o(1),\qquad
 \tau^2 X^{13/6}=o(1).
 \tag{21}
$$
The first follows from $t\le 3/10+o(1)$, and for the others substitute $t=t_0,z=3/1000$, since $w+x$ and $2w+13x/6$ decrease with $t$ and increase with $z$. In particular $K=o(1)$.

Let $\mathbf u,\mathbf v$ be a reduced basis of an integral relation plane in the six-site sum-zero space of (1). Write $R,B$ for their dyadic lengths, $R\ll B$, and $h\asymp RB$ for the dyadic range of the plane covolume. Put $U=\mathbf u/R$, $V=\mathbf v/B$. We count planes at fixed $R,B,h$. At the end, each plane contributes $O(X/h)$ possible pattern vectors, by the primitive wedge and gcd argument of the base note. The lattice in the ambient space can always be identified with $\mathbb Z^5$ by deleting one coordinate, at bounded distortion.

### 2. The unbalanced case

Suppose $R\le h^{5/12}$. Include the $\gg B/R$ sheared representatives per plane from §3 of the base note. The correction in §2 of the curvature supplement uses only the first bound in (21). For fixed $U$ and fixed $V_p,V_r$ with $|U_p V_r-U_r V_p|\gg1$, all possible $V$ lie within $\tau$ of the bounded semialgebraic curve (14). Since $\tau B=o(1)$, the elementary covering bound with mesh $1/B$ gives $O(B)$ possibilities. The two fixed coordinates have $O(B^2)$ choices, and $U$ has $O(R^5)$. Divide by the number of shears. We obtain
$$
 \ll R^6 B^2\ll h^2 R^4\ll h^{11/3}
 \tag{22}
$$
planes.

### 3. The balanced case and projective normalization

Now let $R>h^{5/12}$. We need just one reduced basis for each plane. Fix $\mathbf u$, and choose $p,r$ with $|U_p|\gg1$ and $|U_pV_r-U_rV_p|\gg1$. This is possible by taking $p$ of maximal magnitude in $U$ and using the lower bound on the wedge. Replace $V$ by
$$
 Z=\frac{V-(V_p/U_p)U}{V_r-V_pU_r/U_p}.
$$
It has $Z_p=0,Z_r=1$, is uniformly bounded, and specifies the plane uniquely given $\mathbf u$. The estimate (6) holds for $Z$ by linearity. Thus the same correction as above puts every $Z$ within $\tau$ of one fixed curve for $U,p,r$, now with the two coordinates $0,1$. The gap, size and wedge conditions of that lemma hold.

Two elementary determinant estimates govern these normalized points.

* For three points, if the triangle they form has area less than $c/(RB^3)$, the points are collinear. Indeed the wedge of $\mathbf u$ and their three original integer vectors $\mathbf v_j$ has norm bounded by $C RB^3$ times this area, by subtracting the first normalized point from the other two. An integer wedge has norm at least one if nonzero. Modulo $U$, the normalized points are in a common affine chart. More explicitly, a linear dependence among $U,Z_1,Z_2,Z_3$ has zero coefficient of $U$ by looking at coordinate $p$, and the other coefficients sum to zero by coordinate $r$.
* If two distinct points come from a common rational three-dimensional subspace containing $\mathbf u$, of primitive lattice covolume $D$, their distance is at least $cD/(RB^2)$. Indeed the wedge of $\mathbf u$ and the two corresponding integer vectors is a nonzero multiple of the primitive wedge and has norm at most $C RB^2$ times their distance. A line containing two distinct points specifies a unique such subspace, the span of $U$ and these points. All normalized points for this subspace lie on this line by the two prescribed coordinates.

Set $M=RB^3\ll h^{13/6}$, using the balanced condition. Use bounded $C^2$ charts for the nearby curve exactly as in §4 of the curvature supplement, now dividing into intervals of length
$$
 \ell=c'\min(M^{-1/3}, (M\tau)^{-1}).
$$
The triangle areas for normalized points near one short arc are $O(\ell^3+\tau\ell+\tau^2)$. By (21) and a small fixed $c'$ they are less than $c/M$. Consequently the normalized points for each arc lie on one line if there are at least two. The number of arcs is
$$
 \ll M^{1/3}+M\tau.
 \tag{23}
$$
The line-tube argument of the curvature supplement gives a bounded number of pieces of projected arclength $O(K)$ near that line, on the entire curve. Spacing now shows that for a fixed line with covolume $D$ there are
$$
 \ll 1+RB^2 K/D
 \tag{24}
$$
distinct normalized points within $\tau$ of the curve. This estimate uses no grid in the normalized coordinates.

### 4. Splitting by the covolume of the three-dimensional subspace

Set $D_0=a^{1/40}$. Count arcs with at most one point, and arcs whose line has $D\ge D_0$, using (23)–(24) for each $\mathbf u$. This gives at most a constant times
$$
 R^5(M^{1/3}+M\tau)(1+RB^2K/D_0)
 \ll h^{19/6}+h^{9/2}\tau+
     h^{14/3} K/D_0+h^6\tau K/D_0.
 \tag{25}
$$
For example the third monomial is $R^{19/3}B^3 K/D_0$, and one uses $R\ll\sqrt h$ after extracting $h^3$. Only boundedly many choices of the two coordinate indices occur.

For the rest, count the three-dimensional subspaces first. In each dyadic covolume range $D\le D_0$ there are $\ll a^{o(1)}D^5$ such rational subspaces by the integral-minor count in D Proposition 7.9, applied in the ambient lattice of dimension five. Each permits $O(R^3)$ integer vectors $\mathbf u$ by elementary packing in dimension three with minimum distance at least one. For each such vector and choice of the two coordinate indices there is at most one line, on which (24) counts **all** the normalized points regardless of the number of arcs. This costs in total
$$
 \ll a^{o(1)}(D_0^5 R^3+D_0^4 R^4 B^2 K)
 \ll a^{o(1)}(D_0^5 h^{3/2}+D_0^4 h^3 K).
 \tag{26}
$$

### 5. Exponents

In (22), (25), (26) each power of $h$ exceeds one. Thus even with $O(X/h)$ possible gcd multiples per plane and all dyadic sizes, one can replace $h$ by $X$ at subpower cost. The seven resulting exponents for the pattern count are
$$
 \frac{11x}{3},\quad \frac{19x}{6},\quad
 \frac{9x}{2}+w,\quad
 \frac{14x}{3}+k-\frac1{40},\quad
 6x+w+k-\frac1{40},\quad
 \frac18+\frac{3x}{2},\quad
 \frac1{10}+3x+k .
 \tag{27}
$$
Add $B_*/17$ to each by (3) with $m=n=1$. Each resulting expression decreases with $t$ and is convex in $z$. Checking $t=t_0$ at $z=0$ and $3/1000$ thus suffices. The respective maxima over the two endpoints, rounded **up** to six decimals, are
$$
 0.291102,\quad 0.252640,\quad 0.240245,\quad
 0.281486,\quad 0.288591,\quad 0.249435,\quad 0.287899 .
$$
All are strictly less than $19/65$. This bounds the ordinary contribution. The charging argument in §§4–5 of the base note applies without change, with its independent pairs contributing $a^{o(1)}X^3 H^{1/2}$. Hence $t\le19/65+o(1)$. Summation over the windows proves the result. $\square$

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
