# Consecutive exceptional patterns in finite Pierce expansions

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Comparison updated 15 December 2026.** [Jason Davies, Theorem 1.1](https://hexagonmath.org/pdf/2612.01539v1#page=1) gives the stronger uniform bound $P(a,b)\le a^{1/4+o(1)}$. See the [comparison](../../PRIOR-WORK.md#pierce-expansions) for the dates and scope.

**Partial Lean.** Lean checks selected separation, transition and optimization steps. The final exponent depends on the written arguments and the cited estimates.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [A curvature refinement for the Pierce pattern count](CURVATURE.md) · [Counting projected directions in the Pierce problem](DIRECTIONS.md)

**Strongest bound in this folder.** The final [projected-directions supplement](DIRECTIONS.md) gives $P(a,b)\ll_\epsilon a^{19/65+\epsilon}$, with $19/65=0.29230769\ldots$. For the proof, read this base note, then §§2–4 of [the curvature argument](CURVATURE.md), then [the last supplement](DIRECTIONS.md). Each stage also gives its own weaker bound. All rely on the per-pattern conclusions of Davies. The first two stages are included so that the later arguments can be checked independently of their final exponent calculations.

The proof is on paper, with a partial Lean formalization described at the end. It has not been peer reviewed.

Fix $a>b>0$ integral. Write $b_0=b$, $b_{i+1}=a\bmod b_i$ until $b_N=0$, and $P(a,b)=N$.

**Theorem.** For every $\epsilon>0$,
$$
 P(a,b)\ll_\epsilon a^{\beta+\epsilon},\qquad
 \beta=\frac{421-\sqrt{85}}{1406}=0.2928737237145\ldots .
$$
An unoptimized version of the argument gives $70/239=0.2928870\ldots$.

### Sources and scope

* [Shallit's problem](https://mathoverflow.net/questions/164129/improving-known-bounds-for-pierce-expansions-cash-prize) asks for bounds on the worst case. His suggested $O((\log a)^2)$ remains open here. [Chase and Pandey](https://arxiv.org/abs/2211.08374) improved the exponent $1/3$ to $1/3-2/177$.
* We rely on [Jason Davies, *Hankel determinants and the length of finite Pierce expansions*, version 1 (27 October 2026)](https://hexagonmath.org/pdf/2610.00588v1), abbreviated **D**. See also [the paper and Lean sources](https://github.com/jasondavies/pierce-length-bound). D credits GPT-6-Astra for the argument and proves an exponent of $0.2941336553\ldots$.
* [Gh0stBlock's Codex-assisted proof (28 November)](https://github.com/Gh0stBlock/pierce-expansion-bound) gives $49/167=0.29341317\ldots$, already below $5/17$. We use [its basis shearing argument](https://github.com/Gh0stBlock/pierce-expansion-bound/blob/main/refinement.md) to count actual patterns. We give the details needed here, including an alternative separated-node argument for proximity to the moment curve. We do not need the treatment of low-degree curves from that proof.

Our additional observation concerns the exceptional patterns for which D's most useful curve estimate is unavailable. An exceptional start may be followed by another one at low cost, but the cheap transitions cannot continue for four consecutive transitions. The other double exceptions impose two independent determinant conditions. Counting them costs $X^{3+o(1)}$ rather than $X^{4+o(1)}$, with $X$ the height scale. This allows the use of D's joint coordinates for the larger class of ordinary patterns.

## 1. The window and the inputs from D

A window is the run of $T$ orbit terms in $[A,2A)$. Use dyadic $A$. Throughout, factors $a^{o(1)}$ can be bounded by $C_\eta a^\eta$ for every fixed $\eta>0$. We may assume $a$ large and $T\ge a^\beta$. Put
$$
 q_j=\lfloor a/b_j\rfloor,\quad d_j=b_j-b_{j+1},\quad k_j=q_{j+1}-q_j,\qquad
 H=\lfloor 28a/(AT)\rfloor+1 .
$$
Quotients increase strictly, so $H\asymp a/(AT)$. Each drop $d$ occurs at most $\Delta=\max_{m\le 2a}\tau(m)=a^{o(1)}$ times, since $b_j\mid a+d_j$ and the remainders are distinct. Summing the drops within a window gives $A\gg T^2/\Delta$. At a start $i$, suppress $i$ in the subscripts for the next few states, so $q=q_i$ and $s_j=q_{i+j}-q_i$ in global indexing. Following D, form the matrix with five columns
$$
 (d_j,k_j,r_j)^{\mathsf T},\qquad
 r_j=k_j(s_j+s_{j+1})+k_{j+1},\qquad 0\le j\le4 .
$$
Its pattern is the vector of the ten maximal minors. A good start has nine terms in the window starting there and $k_0,\ldots,k_6\le H$. We use the following facts from D. Set
$$
 X\asymp A^4 H^6/a^3,\qquad S\asymp A^3H^3/a^2,\qquad Y\asymp A^5H^{10}/a^4
$$
with the constants of D, rounding as in that paper. In particular $X\ge1$ by a positive minor.

1. At a good start each minor is at most $X$ in absolute value. The consecutive minors $p_{012},p_{123},p_{234}$ are positive. See D §7, in particular Lemma 7.1 and Proposition 7.8.
2. In the five-dimensional column-index space take the two-dimensional kernel of the matrix. Map any vector $z$ of the kernel to a vector $w$ in six coordinates by
$$
 w=(-z_0,z_0-z_1,z_1-z_2,z_2-z_3,z_3-z_4,z_4).
 \tag{1}
$$
This is a lattice isomorphism of the ambient integer space onto the sum-zero lattice. The kernel becomes a plane $L$ on which $w\mapsto(w_0,w_5)$ is invertible, by $p_{123}\ne0$. The vector in $L$ with $w_5=0,w_4=1$ on its first five sites has the form
$$
 \gamma=(\rho,-\rho-\varphi,\varphi-\chi,\chi-1,1),
 \qquad \rho,\varphi>0>\chi .
$$
This is the cofactor formula in D §7 with Lemma 7.5. The analogous vector with $w_0=0,w_5=1$ is $\gamma'$ on sites $1,\ldots,5$ for the next start. Indeed a shift of the $r$ row only adds a multiple of the $k$ row. A start is **exceptional** when two entries of $\gamma$ sum to zero. The only possible pairs of indices are
$$
 \mathcal E=\{03,12,23,14\} ,
 \tag{2}
$$
where $03$ denotes $\{0,3\}$, etc. This follows by adding pairs in the formula above.
3. For each nonexceptional pattern and any fixed positive integers $m,n$, the number of its good starts in this window is at most
$$
 a^{o(1)}\left(1+\mathcal B^{1/(10n+7m)}\right),\qquad
 \mathcal B=\max(H,S^m,Y^n).
 \tag{3}
$$
This is the per-pattern estimate in the proof of [D Proposition 8.14](https://hexagonmath.org/pdf/2610.00588v1#page=29). In detail, the free-node triples are distinct for a fixed pattern and lie on at most 24 integral curves. Nonexceptional components have even degree by Corollary 8.5. The discarded components and conics cost $a^{o(1)}$ by Lemma 8.3 and Proposition 8.10. For the rest the powered graph has degree at least $10n+7m$ by Lemma 8.13, giving (3) by the uniform integral-curve bound used there. The scale hypothesis of Proposition 8.14 is used solely to exclude lines in the exceptional case.
4. Each exceptional pattern contributes at most $a^{o(1)}H^{1/2}$ starts **among those not on line components**, by the same proof. The argument of [D Lemma 8.6](https://hexagonmath.org/pdf/2610.00588v1#page=23), before applying its final size hypothesis, shows that a line through a good start forces $k_1\le 2X$ or $k_2\le 2X$. The four possible directions lead respectively to $s_3=0$, $k_1=1$, $k_2=1$ or $k_1+k_2+k_3\le 2X$. We will exclude all four directly.

Write $T=a^t$ and $A=T^2 a^z$, so $z\ge-o(1)$. We have
$$
 H\asymp a^{1-3t-z},\quad X\asymp a^{3-10t-2z},\quad
 S\asymp a^{1-3t},\quad Y\asymp a^{6-20t-5z}.
 \tag{4}
$$
If $z\ge1/100$, we can apply D Proposition 8.14 as stated, with $m=n=1$. Indeed $X^2/H\ll a^{5-17t-3z}=o(1)$ ensures the scale hypothesis. The three terms there are $X^5,X^4 H^{1/2},X^5\max(H,S,Y)^{1/17}$ up to subpower factors. At $t=\beta,z=1/100$ every exponent is less than $\beta$ and they are nonincreasing in both variables. This contradicts $T\ge a^\beta$ for large $a$. Hence we may take $z<1/100$.

## 2. Well separated blocks

We can select $\gg T$ initial indices such that their next twelve increments, numbered $0,\ldots,11$, are at most $H$ and their corresponding drops are at least $T/(100\Delta)$. Require fourteen terms in the window starting there. Indeed at most $T/28$ increments exceed $H$, at most $T/100$ drops are too small by the divisor bound, and each spoils at most twelve initial indices. The endpoint losses are bounded.

At all these increments, the identity $k_j b_{j+1}=q_jd_j+d_{j+1}$ and $q_j\gg a/A$ give
$$
 k_j\gg \frac{aT}{A^2\Delta}\gg X\frac{T^7}{a^2\Delta}.
 \tag{5}
$$
In particular $k_j>2X$ since $\beta>2/7$. This excludes lines as required above. Each of the first five starts in a selected block is good, with an extra increment available for a Taylor expansion.

For any one of those starts let $D_0=s_5$ and $u_j=s_j/D_0$ for $0\le j\le5$. Write $\delta=c T^2/(A\Delta)$ for an absolute $c>0$ sufficiently small. Then $D_0\gg H\delta$ and the $u_j$ in $[0,1]$ have successive gaps at least $\delta$. For all $w\in L$ with $\|w\|_\infty\le1$ we claim
$$
 \left|\sum_{j=0}^5 w_j u_j^\ell\right|
 \ll \delta^{-3}(H^{-1}+T^{-1}),\qquad \ell=0,1,2,3.
 \tag{6}
$$
In fact the sums against $1,s_j,s_j^2+k_j,b_j$ are zero by (1) and the three matrix rows. This proves the first three bounds. For the fourth, iterate the division equation four times and expand the reciprocals at $q$. For $0\le j\le5$ this gives
$$
\begin{aligned}
 b_j/a={}&q^{-1}-(1+s_j)q^{-2}
 +(s_j^2+s_j+s_{j+1}+1)q^{-3}\\
 &-\big(s_j^3+s_j^2+s_js_{j+1}+s_{j+1}^2+
             s_j+s_{j+1}+s_{j+2}+1\big)q^{-4}
 +O(H^4q^{-5}).
\end{aligned}
$$
Here the products of the first one through four reciprocals have alternating signs, with remaining term $O(q^{-5})$. The indices through $j+3$ are available, $s_{j+3}\ll H$ and $H/q\ll1/T$. The coefficient of $q^{-3}$ is $s_j^2+k_j+2s_j+1$. Summing against $w$ therefore leaves $\sum w_js_j^3=O(H^2+H^4/q)$. Dividing by $D_0^3$ proves (6).

Put $E=\delta^{-6}(H^{-1}+T^{-1})$. By inverting a four-site Vandermonde matrix we can correct $w$ by $O(E)$ to annihilate the powers $0,1,2,3$ of $u$ exactly. The inverse has norm $O(\delta^{-3})$ by the Lagrange interpolation formula. Moreover **no nonzero vector of $L$ has two zero coordinates**. A vector supported on at most four coordinates, normalized to sup norm one, would by that same inversion have norm $O(E)$.

For both claims the precision is ample. In fact $E\sqrt X=o(1)$ by (4), since the exponents for the two terms are
$$
 \tfrac12-2t+6z+o(1),\qquad
 \tfrac32-6t+5z+o(1).
$$
Both are strictly negative in our range. Since $X\ge1$, this also gives $E=o(1)$.

## 3. Counting all patterns in these blocks

We give details to specify the lattice convention and the multiplicities. This step uses the idea of [Gh0stBlock, refinement §1](https://github.com/Gh0stBlock/pierce-expansion-bound/blob/main/refinement.md).

The primitive plane lattice in the kernel of the five-column matrix has exterior product equal, up to sign, to the dual of the primitive part of the minor vector. Indeed the signed complementary minors give the kernel by exterior duality, and a basis of the saturated kernel has primitive wedge since it extends to a basis of the ambient integer lattice. The fixed map (1) preserves primitivity in the sum-zero lattice and distorts lengths by bounded factors. If $g$ is the common gcd of the minors, the height $h$ of this plane, measured by the covolume of its integer lattice, satisfies $h\ll X/g$. A plane and $g$ specify the pattern up to sign.

Choose a reduced lattice basis $U,V$ with dyadic lengths $R\lesssim S_0$ and $R S_0\asymp h$. This uses only planar reduction. For example take a shortest nonzero vector, extend it to a basis and subtract the nearest integer multiple of that vector from the second. Each plane gives $\gg S_0/R$ distinct pairs $U,V+jU$ with both lengths bounded by constants times $R,S_0$ respectively. A pair determines its plane.

Normalize the vectors of each pair by dividing respectively by $R,S_0$ and use five independent coordinates in the sum-zero space. By (6) and the correction argument the normalized pair is within $O(E)$ of a bounded semialgebraic set of dimension at most 8 in $\mathbb R^{10}$. Indeed the normalized nodes $0=u_0<u_1<\ldots<u_4<u_5=1$ have four parameters, and each vector belongs to a two-dimensional nullspace of their four moment rows. This set has bounded description complexity, independent of $a$. A bounded semialgebraic set of dimension at most 8 and fixed complexity is covered by $O(R^8)$ balls of radius $1/R$, by the [Yomdin–Gromov algebraic lemma](https://arxiv.org/pdf/2009.02082#page=2) with first derivatives bounded. Here $E\ll 1/R$. Each enlarged ball has $O((S_0/R)^5)$ grid pairs by the two mesh sizes. Dividing by the shearing multiplicity gives
$$
 O\left(R^8(S_0/R)^5 R/S_0\right)=O(h^4)
$$
planes per dyadic range. Bounded small $R$ causes no change. Summing dyadically and then over $g$ using $\sum g^{-4}<\infty$ gives
$$
 \#\{\text{patterns at the first five starts of selected blocks}\}
 \ll a^{o(1)} X^4 .
 \tag{7}
$$

## 4. Why two consecutive exceptions are useful

Take consecutive exceptional starts in one selected block. Choose one of the vanishing pairs $I\in\mathcal E$ at the first and $J\in 1+\mathcal E$ at the second, now indexed on the same six sites. For $w$ in the sum-zero space let $e_i(w)=w_i$ and $e_I(w)=\sum_{i\in I}w_i$. On the plane $L$,
$$
 e_I\ \text{is proportional to } e_5,\qquad
 e_J\ \text{is proportional to } e_0 .
 \tag{8}
$$
This follows by testing on the kernel lines $w_5=0$ and $w_0=0$ respectively. The two endpoint functionals are independent on $L$.

Consider the four functionals $e_5,e_I,e_0,e_J$ on the **ambient** sum-zero space. Modulo the endpoint functionals we are testing the two indicators of $I,J$ restricted to $\{1,2,3,4\}$, modulo the constant vector. These are nonempty proper subsets. Two such indicators are dependent modulo constants precisely when the subsets agree or are complementary.

* Equality occurs only for $I=J=14$ or $I=J=23$. Then $e_I$ is zero on $L$ by (8), so a nonzero vector of $L$ vanishing at one site in $I$ must vanish at both. Section 2 rules this out.
* In the complementary case the possibilities, written in the **local** four labels (2) for each start, are
$$
 14\longrightarrow12,\qquad
 12\longrightarrow23,\qquad
 23\longrightarrow03 .
 \tag{9}
$$
For example, after $14$ the complementary sites are $23$, which become $12$ at the next start. The endpoint pairs give only singletons after restriction and cannot have complementary triples in the list.

Consequently among any five consecutive exceptional starts as above there is a consecutive pair for which the four functionals are independent on the ambient space. Indeed choose one allowed label at each start. A path using only (9) has at most three edges.

### The cost of an independent pair

Fix labels giving four independent functionals. Complete them to a coordinate system on the sum-zero space with a fifth integer linear functional. Only finitely many such coordinate systems are needed. Use the same reduced bases and shears as in §3. The integer array of their values has two rows with entries $O(R)$ and $O(S_0)$. Its first two columns are proportional by (8), and so are columns three and four.

In a two-column block with nonzero first row, the number of arrays of rank at most one is $O(RS_0\log(2R))$. To see this, write both rows as multiples of a primitive integer pair of sup norm $l\ll R$. There are $O(l)$ choices for the direction, $O(R/l)$ for the nonzero first multiple, and $O(1+S_0/l)$ for the second. A block with zero first row allows $O(S_0^2)$ choices. The two blocks cannot both have zero first row since the first basis vector would vanish at both endpoints. The last column has $O(R S_0)$ choices.

If both first rows are nonzero, we have $O(h^3\log^2(2h))$ choices even before dividing by shear multiplicity. If one is zero, dividing by that multiplicity gives
$$
 O\left(S_0^2 R S_0\log(2R)\cdot R S_0\cdot R/S_0\right)
 =O(h^3\log(2h)).
$$
All the shears preserve (8) and the zero status of the first row. The coordinate arrays determine their vector pairs. Summing over the dyadic ranges, the finitely many labels and the gcd as in §3 proves
$$
 \#\{\text{patterns at the first start of such an independent pair}\}
 \ll a^{o(1)} X^3 .
 \tag{10}
$$

## 5. Exponent

Charge each selected block to one of its first five starts. Use a nonexceptional start if possible. Otherwise use the first start of an independent pair from §4. A start is charged at most five times. By (3), (5), (7) and (10),
$$
 T\ll a^{o(1)}
 \left( X^4 \max(H,S^m,Y^n)^{1/(10n+7m)}
            +X^3 H^{1/2}\right).
 \tag{11}
$$
The harmless unit term in (3) is absorbed since $H\ge1$. By (4), the second term alone gives $t\le19/65+o(1)$. For the first term put $D=10n+7m$. Substitution and $z\ge-o(1)$ give
$$
 t\le
 \max\left(\frac{12D+m}{41D+3m},\,
           \frac{12D+6n}{41D+20n}\right)+o(1).
 \tag{12}
$$
Here $1-3t\ge-o(1)$ by $H\ge1$. For $m=n=1$ the larger fraction is $70/239$. Let $m/n$ approach $(6-20\beta)/(1-3\beta)$ through positive rationals. The two fractions both tend to $\beta$, since
$$
 (41\beta-12)\left(\frac{10}{6-20\beta}+\frac7{1-3\beta}\right)=1
 \quad\Longleftrightarrow\quad
 703\beta^2-421\beta+63=0
$$
in this range. Choose the two powers before sending $a$ to infinity, allowing any prescribed positive slack in the exponent. The number of dyadic windows is $O(\log a)$, completing the proof. $\square$

## Verification boundary

The Lean project checks the finite transition argument, the quantitative implication from approximate moments to separation, and the exponent arithmetic. It does **not** formalize the entire theorem. In particular the selection and expansion, lattice counting, parametrization, application of D, and asymptotic passage from the windows to the final bound are on paper.

* [Separation](Pierce/Separation.lean) proves that if every nontrivial integer combination of the two relation rows has its first four moments bounded by $\eta$ times a maximal entry, with $8\eta<\delta^3$, then every two-coordinate projection has rank two. The proof uses a cubic interpolation polynomial. This applies to the integral cofactor rows in §2, with $\eta$ as in (6).
* [Transition](Pierce/Transition.lean) proves that along any five labelled starts satisfying the consecutive separation and vanishing hypotheses, some adjacent pair admits an injection of the sum-zero integer rows using the four specified coordinates and one additional coordinate. This is exactly the recovery property required by the array count.
* [Exponents](Pierce/Exponents.lean) verifies the strict exponent margins, the rational bound, the balancing equations and the optimal real-weight inequality before the rational limiting argument. It also checks the size conditions and all seven regular exponent estimates in the projected-directions supplement. The differential geometry and the counting proof in the supplements are on paper.

Using the pinned Lean version and Mathlib revision in this folder, run

```sh
lake exe cache get
lake build Pierce
lake env leanexport Pierce -- Pierce.five_starts Pierce.separated_of_moments Pierce.outer Pierce.inner Pierce.unoptimized Pierce.exceptional Pierce.beta_bounds Pierce.optimized Pierce.direction_outer Pierce.direction_margins Pierce.direction_regular > .lake/p.export
lake env leanchecker --from-export .lake/p.export
```

These declarations built and replayed successfully with the default Lean kernel on December 12, 2026. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
