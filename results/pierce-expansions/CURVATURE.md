# A curvature refinement for the Pierce pattern count

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This written argument builds on [the consecutive-exceptions proof](README.md), referred to as the base note. All notation and the inputs from Davies are as there. The Lean checks in that note do not cover this supplement.

**Theorem.** Uniformly in $0<b<a$,
$$
 P(a,b)\ll_\epsilon a^{816/2789+\epsilon},\qquad
 \frac{816}{2789}=0.29257798494\ldots<\frac{12}{41}.
$$

The extra saving comes from replacing $X^4$ in (7) by $X^{23/6}$ near the critical range. We fix the shorter of the two integral relation vectors. After fixing two coordinates of the other vector, its remaining coordinates lie near a space curve with nonzero curvature. A lattice triangle argument then saves a power.

## 1. Ranges and notation

Write $b_* = 816/2789$. It suffices to handle $t\ge b_*$. For $z\ge1/100$ the outer-range argument of the base note applies, since even at $t=b_*$ the three estimates there and the scale inequality are strict. The construction and conclusions through (11) of the base note apply unchanged for $z<1/100$. Indeed $7b_*>2$ and both exponents after (6) are still strictly negative. For $z\ge1/500$ in this last range, (11) with $m=n=1$ suffices. At $t=b_*, z=1/500$ the regular exponent $4(3-10t-2z)+\max(1-3t,6-20t-5z)/17$ is less than 0.290, and the exceptional term works even for $z=0$, since $19/65<b_*$. The exponents decrease in $t$ and are nonincreasing in $z$.

Hence take $-o(1)\le z<1/500$. Write $R,B$ for the dyadic lengths of a reduced basis in §3 of the base note ($B=S_0$ there). Keep all the sheared pairs. Thus $1\ll R\ll B$, $RB\asymp h\ll X$ and each plane yields $\gg B/R$ pairs. Divide the two vectors by $R,B$ respectively and denote them by $U,V$. They are bounded, have sum zero, and their wedge has norm bounded below by a positive absolute constant. The coordinates are on meshes $1/R,1/B$ respectively. We allow absolute constants in all bounds below.

Write $u=(u_0,\ldots,u_5)$ for the normalized nodes, $u_0=0,u_5=1$. The gap is at least $\delta$ of §2. By (6) in the base note, both vectors have moments through degree three of absolute value at most $C\delta^{-3}/H$, since $H\ll T$. Set
$$
 \tau=C_0\delta^{-11}/H
$$
for an adequately large absolute constant. The useful estimates are
$$
 \tau X^{4/3}=o(1),\qquad \tau\delta^{-7}X=o(1),\qquad
 \delta^{-13}/H=o(1).
 \tag{13}
$$
In fact their exponents in $a$, up to $o(1)$, are $3-(31/3)t+(28/3)z$, $2-7t+17z$, $-1+3t+14z$. The first two are negative at $t=b_*,z=1/500$. The third is negative since $X\ge1$ forces $t\le 3/10+o(1)$ by (4).

## 2. Fixing one relation and two coordinates of the other

Choose distinct indices $p,r$ with $|U_p V_r-U_r V_p|\gg1$, possible by the wedge bound. With $U,V_p,V_r$ fixed, we claim $V$ is within distance $\tau$ of the exact locus
$$
 \sum U_i x_i^j=\sum W_i x_i^j=0\quad(0\le j\le3),
 \qquad W_p=V_p,\quad W_r=V_r ,
 \tag{14}
$$
projected onto the $W$ coordinates. Here $x_0=0,x_5=1$, the gaps are at least $\delta/2$, and $\|W\|\le C$ for a fixed large constant. All sums in this supplement run over the six sites unless otherwise specified.

At least five coordinates of $U$ have magnitude $\gg\delta^3$. Indeed keep the four largest and solve for them with their Vandermonde matrix. If $M_5$ is the fifth largest magnitude, we get $\|U\|\ll\delta^{-3}(M_5+\delta^{-3}/H)$. Use $\|U\|\gg1$ and (13). In particular three interior coordinates have magnitude $\gg\delta^3$. Move just these three nodes. The Jacobian of the three nonconstant $U$ moments in them has entries $j U_i u_i^{j-1}$. Its inverse has norm $O(\delta^{-5})$ by three-site interpolation. The second derivatives are bounded. Thus the three moments can be made exactly zero by moving the nodes by $O(\delta^{-8}/H)$. Explicitly, write $F$ for the three moments, $J$ for this Jacobian at the initial site, and iterate $v\mapsto v-J^{-1}F(v)$ on a ball of radius $2\|J^{-1}\|\|F(u)\|$ about the initial triple. It is a self-map of Lipschitz constant at most $1/2$ by the third bound of (13). If the radius is zero there is nothing to do.

The new gaps are at least $\delta/2$, and the $V$ moments are now $O(\delta^{-8}/H)$. Solve for a change in its four coordinates other than $p,r$. The inverse Vandermonde bound is $O(\delta^{-3})$, giving the claimed distance. No rationality of the corrected points is needed.

## 3. Curvature of the exact locus

**Lemma.** On the locus (14), projection to $W$ is an immersion of a smooth one-dimensional manifold, prior to the closed size and gap cutoffs. The curvature of the projected curve is at least $c_0\delta^7$ with an absolute $c_0>0$, under the size, gap and wedge bounds above.

**Proof.** Throughout this proof $U$ is fixed. Write $D_i=\prod_{j\ne i}(x_i-x_j)$. By interpolation the two-dimensional space annihilating powers $0,1,2,3$ consists of the vectors
$$
 \left(\frac{A x_i+B_0}{D_i}\right)_{i=0}^5.
 \tag{15}
$$
Indeed the coefficient of degree five in the interpolating polynomial for any polynomial of degree at most four vanishes. In particular $U$ has at most one zero coordinate. The Jacobian of its three constraints in the four interior nodes has rank three. For each such node configuration $W$ is uniquely and smoothly fixed by its two specified coordinates. The two coefficient pairs in (15) are independent by the choice of $p,r$.

Use a regular local parameter and denote differentiation by a dot. The tangent $v_i=\dot x_i$ satisfies $\sum U_i v_i x_i^j=0$ for $j=0,1,2$. Allowing the two endpoints to move temporarily, these equations have a three-dimensional solution space containing the two-dimensional space of affine velocities. Nonzero tangents with the endpoints fixed are never affine. A parameter-dependent affine change of all the nodes leaves both moment relations and the vector $W$ unchanged.

First suppose $U_i=A(x_i-c)/D_i$ with $A\ne0$ and $c$ finite and distinct from all nodes. The velocity $1/(x_i-c)$ satisfies the tangent equations and is not affine. By scaling the local parameter and choosing an affine change equal to the identity at the given point we may therefore take
$$
 v_i=\frac1{x_i-c}
$$
at that point. In a neighborhood the velocities are smoothly varying linear combinations of this reciprocal vector and the two affine velocities. Smoothness follows from the rank of this basis and (15).

Put $L=\sum W_i v_i$ and $S_1=\sum v_i$. Then $L\ne0$ by partial fractions. In fact for $W_i=(C_1x_i+C_2)/D_i$ we get $L=-(C_1 c+C_2)/\prod_i(c-x_i)$ and the numerator is nonzero by independence. Differentiating (15) for $U$, with $U$ constant, gives
$$
 \dot D_i/D_i=-v_i(S_1-v_i),\qquad
 0=\dot A/A+(S_1-\dot c)v_i .
$$
Thus $\dot c=S_1$. It follows that the acceleration of the nodes is
$$
 \dot v_i=-v_i^3+S_1v_i^2+\lambda v_i+\mu x_i+\nu
 \tag{16}
$$
for scalars $\lambda,\mu,\nu$ coming from derivatives of the velocity coefficients.

Differentiate (14) for $W$. With $Q_j(x)=(x-c)^j$, taking the current $c$ as a **fixed** coefficient in these test polynomials, one finds
$$
 \langle\dot W,1\rangle=0,\quad
 \langle\dot W,x\rangle=-L,\quad
 \langle\dot W,x^2\rangle=-2cL,\quad
 \langle\dot W,x^3\rangle=-3c^2L .
 \tag{17}
$$
Here brackets evaluate the polynomial at the current nodes and pair with the vector indicated. In particular $\dot W\ne0$ and $Q_2,Q_3$ annihilate $\dot W$. Differentiating twice yields
$$
 \langle\ddot W,Q_2\rangle=-2S_1L,\qquad
 \langle\ddot W,Q_3\rangle=3L.
 \tag{18}
$$
For clarity the general second derivative is
$-2\sum\dot W_i Q'(x_i)v_i-\sum W_i(Q''(x_i)v_i^2+Q'(x_i)\dot v_i)$.
Inserting (16), the first sum with its prefactor gives zero for $Q_2$ and $6L$ for $Q_3$. The other terms give $-2S_1L$ and $-3L$ respectively.

The two fixed coordinates of $\dot W$ vanish, so four-site interpolation applied to (17) gives
$$
 \|\dot W\|\ll \delta^{-3}(1+|c|^2)|L| .
 \tag{19}
$$
To bound curvature from below it suffices to exhibit a bounded test vector perpendicular to $\dot W$ whose pairing with $\ddot W$ has magnitude $\gg\delta(1+|c|^2)^2 |L|^2$. Indeed curvature is the norm of the normal component of acceleration divided by speed squared.

* For $|c|\le2$ and $\min |x_i-c|\ge\delta/40$, we have $|L|\ll1/\delta$, and $Q_3$ works.
* For $|c|\le2$ and $d_0=\min |x_i-c|<\delta/40$, the one largest reciprocal dominates the other five, so $|S_1|\gg 1/d_0\gg |L|$. Use $Q_2$.
* For $|c|>2$, $|L|\ll|c|^{-5}$ by expanding the reciprocal and using the four vanishing moments. Take $Q_3/c+(3/2)Q_2$ minus its constant term. This has bounded coefficients since the linear term cancels. The pairing in (18) is $3(1/c-S_1)L$, of magnitude $\gg |L|/|c|$ since all six reciprocals have the same sign, opposite to $1/c$.

This proves the claimed lower bound in the generic case.

For completeness the immersion also holds in the two omitted cases. If $U_j=0$ the third velocity, modulo affine velocities, is supported on site $j$ alone. We have $W_j\ne0$, so the first moment derivative is nonzero. If $U_i=B_0/D_i$, take velocity $x_i^2$ modulo affine velocities. Then $\sum W_i x_i^4\ne0$ by (15) and independence, so the third moment derivative is nonzero. The curvature bound now follows by continuity. More explicitly, keep the nodes and $W$ fixed and approximate the coefficient pair for $U$ by generic ones in (15). Both the rank-three minor used to solve for three nodes and the pair determinant at $p,r$ stay nonzero in a neighborhood. The implicit parametrizations in the fourth free node thus depend smoothly on the coefficients of $U$ as external parameters, and their projected speeds stay positive. The uniform inequality passes to the limit. $\square$

## 4. Grid points close to a curved arc

We use the following estimate, including for the case of several branches of the projection. Suppose a bounded curve is the image by coordinate projection of a bounded-complexity semialgebraic one-dimensional smooth manifold with semialgebraic restrictions of bounded complexity. The projection is immersive on the part used, which has curvature at least $\kappa_0$ with $0<\kappa_0\le1$. For $B\ge1$ and $0<\tau\le c B^{-4/3}$ with $c$ sufficiently small, the number of points of the grid $B^{-1}\mathbb Z^d$ within $\tau$ of the curve is
$$
 \ll B^{2/3}\left(1+B\sqrt{\tau/\kappa_0}\right).
 \tag{20}
$$
Constants depend only on the fixed ambient dimensions, size bound and description complexity. In the application the manifold is the node and vector incidence (14).

To prove this, parametrize the bounded set by a bounded number of charts of uniformly bounded first and second derivatives using the [Yomdin–Gromov algebraic lemma](https://arxiv.org/pdf/2009.02082#page=2). Projection preserves the derivative bounds. On each parameter interval of length $c' B^{-2/3}$ the projected curve lies within $O((c')^2 B^{-4/3})$ of a line segment of length $O(c' B^{-2/3})$, by Taylor's theorem. Any triangle formed by three nearby grid points has area strictly less than $1/(2B^2)$ when $c,c'$ are small enough. A noncollinear grid triangle has area at least that by taking one nonzero two-coordinate minor. Thus the grid points belonging to that interval lie on one line, unless there is at most one point.

For any line, the portion of the incidence whose projection lies in its radius-$\tau$ tube is a union of a bounded number of arcs and isolated points, by semialgebraic cell decomposition. Each arc may be split into boundedly many pieces on which one of the following holds in a fixed orthonormal frame with first axis parallel to the line. Some transverse coordinate has absolute first derivative with respect to arclength at least a dimensional constant, or some transverse coordinate has absolute second derivative at least a dimensional constant times $\kappa_0$. Indeed the unit tangent and the unit normal in the direction of the curvature vector are perpendicular. At every point one of them has transverse projection of norm at least $1/\sqrt2$. The splitting is uniform since the tangent up to sign and the curvature vector are semialgebraic of bounded complexity. In local graph coordinates they are given by first and second derivatives, normalization and orthogonal projection. These derivatives are semialgebraic uniformly by quantifier elimination, or by implicit differentiation in the fixed minors for (14). No semialgebraic arclength parametrization is required.

On any such piece, the transverse coordinate lies in an interval of length $2\tau$. In the first case the piece has length $O(\tau)$ by monotonicity. In the second case the signed second derivative has one sign and is bounded away from zero by a constant times $\kappa_0$, so the midpoint second difference gives length $O(\sqrt{\tau/\kappa_0})$. These pieces on the **whole** incidence therefore account for at most $O(1+B\sqrt{\tau/\kappa_0})$ grid points on this line within $\tau$ of the projected curve, by spacing on the line. Applying this separately to the line from each short chart interval proves (20). One may enlarge the tube by a factor of two throughout to accommodate open pieces.

## 5. Counting and conclusion

Fix the dyadic lengths and plane-height range. There are $O(R^5)$ choices of $U$ by the sum-zero relation, constantly many choices of $p,r$ and $O(B^2)$ for $V_p,V_r$. For each choice, (13) gives $\tau B^{4/3}=o(1)$ since $B\ll X$. By §§2–4 the number of remaining choices for $V$ is
$$
 O\left(B^{2/3}(1+B\sqrt{\tau\delta^{-7}})\right).
$$
We count the vectors in all six coordinates, so the grid is indeed a subset of $B^{-1}\mathbb Z^6$. Divide by the shear multiplicity $B/R$ as in the base proof. We obtain
$$
 \ll R^6 B^{5/3}(1+B\sqrt{\tau\delta^{-7}})
 \ll h^{23/6}(1+h^{1/2}\sqrt{\tau\delta^{-7}})
 \ll h^{23/6}.
$$
The middle bound uses $RB\asymp h$ and $R\ll B$, separately in the two monomials. The last uses (13). Summation as in §3 of the base note gives $a^{o(1)}X^{23/6}$ patterns. The independent-pair estimate (10) is unchanged. Therefore
$$
 T\ll a^{o(1)}\left(X^{23/6}\max(H,S^m,Y^n)^{1/(10n+7m)}+X^3H^{1/2}\right).
$$
Taking $m=6,n=5$ gives $D=92$. If the regular term controls, use $z\ge-o(1)$ in (4) to get
$$
 t\le\max\left(
 \frac{(23/2)D+6}{(118/3)D+18},
 \frac{(23/2)D+30}{(118/3)D+100}
 \right)+o(1)
 =\frac{816}{2789}+o(1).
$$
The other term gives $19/65+o(1)$ as before. Sum the dyadic windows to obtain the theorem. $\square$

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
