# Polynomial transducer degrees and the order below a power

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Written.** The proof uses the weighted-product theorem. Exact examples test the comparison algorithm. General one-way comparison outside the specified order remains open here.

[Results index](../../README.md) · [Finite checks](compare.py)

We address the [question on the structure of polynomial degrees posed by Endrullis and collaborators](https://joerg.endrullis.de/research/finite-state-transducers/). The results concern infinite words with increasingly long blocks of zeros. There are two main claims.

* For **every** polynomial order $k$ we give a decision procedure for equivalence. Beyond the common atom and the shifted powers, equivalence is simply integer translation of the argument, positive rescaling and addition of a constant.
* We describe the **whole partial order** below $\langle n^k\rangle$ by finite rational data, with a decision procedure for comparison on these data. This includes degrees represented by words that do not themselves come from a polynomial. We give a separate test for a polynomial to lie in that order.

The general comparison problem for two arbitrary polynomials outside this cone is a different question. We do not claim a decision procedure for it here.

## Background and notation

Write $\langle f\rangle=0^{f(0)}1\,0^{f(1)}1\cdots$ for $f:\mathbb N\to\mathbb N$. Write $\sigma\ge\tau$ if a deterministic finite-state transducer with word outputs (possibly empty) takes $\sigma$ to $\tau$, and $\equiv$ for mutual transducibility. A finite prefix may be discarded or inserted. The least degree consists of ultimately periodic words. We use rational polynomials with positive leading coefficient and integer values for all sufficiently large natural arguments. Initial exceptions are harmless.

The foundations we need are the weighted-product theorems for spiralling sequences. See [Endrullis, Karhumäki, Klop and Saarela, *Degrees of infinite words, polynomials and atoms*](https://arxiv.org/pdf/1803.03158#page=10) and especially [Claude and Jörg Endrullis, *Results on the transducer degrees, formalized in Lean 4*, Theorem 2.2](https://joerg.endrullis.de/assets/research/transducer-degrees-note.pdf#page=3). The latter gives the precise forms we invoke. The earlier arXiv paper's Theorem 22 gives the exact comparison for two spiralling sequences. See also [Kaufmann, Theorems 2.6–2.7](https://dmtcs.episciences.org/articles/16986/download#page=4). For a function $g$ tending to infinity and ultimately periodic modulo every positive integer, we use the following consequences.

1. Up to equivalence, every nonperiodic degree below $\langle g\rangle$ is represented by a positive-mass weighted product of a tail of $g$.
2. If $f$ also tends to infinity, $\langle g\rangle\ge\langle f\rangle$ exactly when a tail of $f$ is such a weighted product of a tail of $g$.

Concretely there are positive integers $K,L$, nonnegative offsets $n_1,n_2$, and $0=s_0<s_1<\cdots<s_K=L$ with
$$
 f(n_2+Kq+r)=b_r+\sum_{s_r\le t<s_{r+1}}w_t\, g(n_1+Lq+t),\qquad 0\le r<K.
 \tag{1}
$$
Here $b_r\in\mathbb Q$, the weights are nonnegative rational numbers and each window has positive total weight. The same statement holds with gaps between the used sets of input indices, which can be filled with zero weights. Rational quasi-polynomials with positive-degree branches, positive leading coefficients and integral values on a tail satisfy the hypotheses. To see periodicity, clear denominators and use a period divisible by the denominator times the modulus in each branch.

The 2026 note, Theorems 5.1–5.8, establishes the counts, the classification of powers, rigidity outside a variance interval, the cubic classification and decision procedure, and the structure below $\langle n^3\rangle$. Our aim is to handle arbitrary degree. The results of that note are Lean-checked by its authors. The arguments below are a separate mathematical draft. In particular the number of polynomial degrees, the pure-power order and the full-rank collapse of certain weighted sums are prior work. Compare [Kaufmann's Theorem 5.1 and the generalization following its proof](https://arxiv.org/pdf/2111.06505#page=8). The contribution claimed here is the self-comparison criterion and the resulting all-order classification and comparison within the full cone. A search of public papers, formalizations and AI-assisted work on December 12, 2026 did not locate those general statements. This is not a claim of priority.

## 1. Moment coordinates

Let $F$ have degree $k\ge3$, put $d=k-1$, and write
$$
 F(x)=c_F\sum_{j=0}^{d}\binom{k}{j}m_j(F)x^{k-j}+\text{constant},\qquad m_0(F)=1 .
$$
Thus $c_F>0$. Denote $m_1(F)$ by $\beta_F$. Use $M_F$ for the linear functional on polynomials of degree $\le d$ taking $X^j$ to $m_j(F)$. It need not be positive. Let $H_F$ be its centered version, $H_F(P)=M_F(P(X-\beta_F))$. A point vector means $H_F(P)=P(0)$, equivalently $F(x)=c_F(x+\beta_F)^k+\text{constant}$.

Call the vector **interior** if $(m_1,\ldots,m_d)$ is in the ordinary interior of
$$
 C(I)=\operatorname{conv}\{(t,t^2,\ldots,t^d):t\in I\}
$$
for some compact interval $I$ of length less than 1. This is invariant under translation and decidable by real quantifier elimination. For example, membership in $C(I)$ uses at most $d+1$ nodes by Carathéodory's theorem, and a ball about the vector tests interior. The interval may also be quantified.

Here are three elementary facts we use about this test.

* An infinite-support probability on a closed interval of length **at most** 1 gives an interior vector. Otherwise a nonzero supporting polynomial of degree $\le d$ nonnegative on the interval would vanish on its support. An interior point stays interior when the interval is shrunk slightly, since $(1-\epsilon)X+\epsilon t_0$ with $t_0$ its midpoint induces an invertible affine map tending to the identity.
* For a finite positive distribution on $s$ distinct points in an interval of length less than 1 the vector is interior exactly when $2s>d$. Enlarge the interval a little. Every interior root of a nonnegative polynomial has even multiplicity. Conversely, for $2s\le d$ the product of the squared distances to the $s$ points forces **every** representing probability on the real line to have the same support, and the weights are fixed by Vandermonde inversion.
* If $m$ is interior in $C(I)$, then for all sufficiently fine nets of $I$ the hulls of their moment vectors contain one fixed neighborhood of $m$. Indeed support functions converge uniformly on the unit sphere by uniform continuity. In particular this applies after a uniform $o(1)$ perturbation of the net's moment vectors. Rational points of a rational finite hull have rational convex representations by linear programming.

For a polynomial comparison $G\to F$ in (1), equal order is necessary by positivity. Put $a=L/K\ge1$. In row $r$, give each used absolute input index $i=n_1+t$ probability proportional to its weight, let $N=n_2+r$, and set $D=i+\beta_G-a(N+\beta_F)$. Comparing coefficients in $q$ in (1) gives exactly
$$
 H_F(P)=\mathbb E_D\, H_G\left(P((X+D)/a)\right),\qquad \deg P\le d .
 \tag{2}
$$
In particular $\mathbb E D=0$. To check (2), the leading coefficient fixes the total weight at $c_F/(c_Ga^k)$. Divide the remaining coefficients by the leading coefficient and the corresponding binomial coefficient, then translate by the output mean. Conversely (2) with rational probabilities gives (1) by the same calculation, since the missing constant is free. Equivalently one can use uncentered coordinates with argument $(X+i)/a-N$.

## 2. Equivalence for unrestricted polynomials

**Theorem A.** Two polynomials of the same degree $k\ge3$ give equivalent words exactly in the following cases.

1. Both are interior.
2. Both are point vectors and the reduced denominators of $\beta_F,\beta_G$ agree.
3. Their centered coordinates agree and $\beta_F-\beta_G\in\mathbb Z$. This says precisely $F(x)=wG(x+j)+b$ for $w\in\mathbb Q_{>0}$, $j\in\mathbb Z$, $b\in\mathbb Q$.

These tests are effective. Case 3 can overlap cases 1 and 2. Orders 1 and 2 each have a single degree, and different positive orders are incomparable as recalled above.

**Proof.** First every $G$ maps to every interior $F$ of its order. Fix a witnessing interval $I$ in uncentered coordinates. Use integer scale $a$ arbitrarily large and for each output index $N$ use input indices $aN+i$ with $i/a\in I$. The windows are disjoint and strictly ordered. Negative offsets cause no problem after dropping a prefix. The vectors of $M_G(P((X+i)/a))$ are uniformly $O(1/a)$ from the moment curve at $i/a$, since $I$ is bounded and only finitely many coefficients enter. The third fact in §1 yields rational probabilities realizing $M_F$ exactly. Repeating the row gives (1). In particular these $F$ represent the known degree of $p_k(n)=\sum_{i=0}^{k-1}(kn+i)^k$, since its vector uses $k$ distinct points in $[0,1)$.

The key restriction comes from a **self-comparison at scale $a>1$**. Take a shortest window in (1), which uses an interval of at most $\lfloor a\rfloor$ lattice sites. In (2) we have $H_G=H_F$. There is just one normalized functional fixed by this affine averaging operator. On each power $X^j$, $1\le j\le d$, the diagonal coefficient is $a^{-j}<1$, and the other entries have smaller degree. The fixed functional is therefore integration against the law of
$$
 Z=\sum_{\ell\ge1} D_\ell/a^\ell
$$
for independent copies of that row's $D$. This series converges absolutely and satisfies the distributional fixed-point equation. Its support has diameter at most
$(\lfloor a\rfloor-1)/(a-1)\le1$.
If $D$ is constant then $D=0$ and the vector is a point. Otherwise the support is infinite. For example, varying just the $\ell$th digit of the constant minimum digit sequence gives infinitely many distinct support points, since every cylinder around each sequence has positive probability. The first fact in §1 now gives interior.

Two comparisons in opposite directions compose with the scales multiplied. Indeed repeat the consecutive windows of the outer comparison until their total input length is a multiple of the inner comparison's output period. Start sufficiently far along the tails and rotate the periodic windows to that starting point. Substitution gives (1) with the product scale, since rational positive masses compose. If both scales equal 1 every row has exactly one site, giving case 3. Otherwise the self-comparison argument applies to **both** polynomials. An interior vector has strictly positive variance, whereas a point vector has variance zero. Formula (2) prevents any interior source from mapping to a point. Thus only cases 1 and 2 remain.

Between point vectors the variance identity forces every $D$ to vanish. Consecutive used indices therefore differ by the same integer $a\ge1$, and the exact condition for $G\to F$ is $a\beta_F-\beta_G\in\mathbb Z$ for such an integer. This is equivalent to the reduced denominator of $\beta_G$ dividing that of $\beta_F$. Conversely select that progression and adjust the scale and constants in (1). This proves case 2, and a shift, rescaling and constant adjustment directly realizes case 3. $\square$

## 3. Which polynomials lie below a pure power?

**Theorem B.** For $k\ge3$, $\langle n^k\rangle\ge\langle F\rangle$ if and only if $M_F$ is interior or has a representation by at most $\lfloor d/2\rfloor$ rational atoms of positive rational mass and diameter strictly less than 1.

**Proof.** For a comparison from $n^k$, take a shortest row in (1). The uncentered moment vector comes from the probabilities on the rational sites $i/a-N$. The diameter is at most $(\lfloor a\rfloor-1)/a<1$. Apply §1. Conversely, an interior vector is handled by Theorem A's construction. For a rational representation with sites $t_j$ of diameter less than 1, take a positive integer $a$ clearing their denominators and use the sites $a(N+t_j)$ as inputs for $N$. Successive sets lie strictly one after another. The probabilities times $c_F/a^k$ give the coefficients in (1). $\square$

This criterion is effective even though a rational, rather than real, representation is required. For each $s\le\lfloor d/2\rfloor$ seek $Q=X^s+\sum_{\ell<s}q_\ell X^\ell$ satisfying
$M_F(X^j Q)=0$ for $0\le j<s$.
At the true support size the system is nonsingular by the positive weighted Vandermonde factorization. Ignore singular systems. Factor $Q$ over the rationals, require $s$ distinct rational roots, and check the diameter, positive masses and every prescribed moment. This also explains an obstruction that is invisible in the cubic case. For $k\ge5$ a symmetric pair of irrational sites $\pm\sqrt{2}/4$ with equal weights gives rational data of diameter less than 1, but the unique law cannot come from rational sites. Clearing denominators in the polynomial and adding a constant gives an integer example.

## 4. Finite presentations of the full cone

The following argument also handles **nonpolynomial** transducts. A presentation has $m\ge1$ rows. Row $j$ is a finite probability distribution $\mu_j$ on rational points, with positive rational masses. Require
$$
 \max\operatorname{supp}\mu_j<\min\operatorname{supp}\mu_{j+1}\quad(0\le j<m-1),
 \qquad
 \max\operatorname{supp}\mu_{m-1}<1+\min\operatorname{supp}\mu_0 .
 \tag{3}
$$
Use the two-sided periodic indexing $\mu_{j+mq}=\mu_j+q$, where addition translates the law. The corresponding stream on a tail has row-polynomials
$$
 f(mq+j)=c_j\int(q+t)^k\,d\mu_j(t)+b_j
$$
for rational $c_j>0$ and rational $b_j$ giving integral values. Such coefficients always exist by clearing denominators. Their choice does not affect the degree by (1).

Every presentation is below $\langle n^k\rangle$. Multiply the positions by a common denominator and group the resulting input indices, in the order forced by (3). Conversely, for any nonperiodic word below $\langle n^k\rangle$, the representation theorem gives a weighted product of a tail of $n^k$. In (1) the sites in row $r$ are $(n_1+t)/L$, with probabilities proportional to the positive weights. The inequalities (3) follow from ordering of the windows. The points need not all lie in $[0,1)$. This proves that the presentations, together with a separate bottom element, exhaust the cone.

Call a row **rigid** when its support size is at most $\lfloor d/2\rfloor$, and **flexible** otherwise. By §1 a rigid row is the unique law with its prescribed moments. For a flexible row its moment vector is interior even on an arbitrarily small enlargement of its own support interval.

## 5. A terminating comparison algorithm on presentations

**Theorem C.** For any two presentations $A,B$ with respective laws $\mu_i,\nu_j$ and period lengths $m_A,m_B$, one can decide whether $A\ge B$. The quotient of these presentations under the resulting equivalence, with the periodic degree adjoined, is the partial order below $\langle n^k\rangle$.

**The scale condition.** A positive rational $\lambda=P/Q$ in lowest terms works if one can assign to each output $j\in\mathbb Z$ a nonempty finite set $S_j$ of input row indices and rational probabilities $p_{ji}>0$ on it such that

* $\max S_j<\min S_{j+1}$,
* $S_{j+h Q m_B}=S_j+h P m_A$ for some common positive integer $h$, and the probabilities translate with these sets,
* as vectors of moments through degree $d$,
$$
 \sum_{i\in S_j}p_{ji}\,\mu_i
 \quad\text{and}\quad
 (t\mapsto\lambda t)_*\nu_j
 \quad\text{agree.}
 \tag{4}
$$

Indeed take enough repeats of (1) to advance by entire presentation periods on both sides. If the two increments in periods are $hP,hQ$, compare the polynomial coefficients in the repeat number. A source law is translated by $hP$ per repeat, and a target law by $hQ$. Dividing by leading coefficients gives exactly (4), with the input coefficients $c_i$ absorbed into the probabilities. For instance the weights for the converse are $w_{ji}=p_{ji}c'_j/(c_i\lambda^k)$, with $c'_j$ the target coefficient. The free constants in (1) absorb the terms of order zero. The comparison extends in both directions from a tail by translating the sets and using the same polynomial identities. Conversely, take one period of the assignment sufficiently far to the right and insert zero weights in gaps. This yields (1). Prefix choices are already encoded by the absolute indices of the laws.

**Testing a fixed scale.** The means $u_i$ of the input rows and $v_j$ of the output rows increase strictly and tend to $\pm\infty$ at the two ends. From the mean identities in (4), every $i\in S_j$ satisfies
$$
 \lambda v_{j-1}<u_i<\lambda v_{j+1}.
 \tag{5}
$$
Thus for each of $Qm_B$ consecutive output rows list all nonempty subsets of finitely many candidate indices. Test the moment equations and positivity for each subset by rational linear programming. Make a directed graph with these lists as consecutive layers. Connect compatible consecutive sets using strict order, translating the first layer by $Pm_A$ at the wrap. The required assignment exists precisely when this finite graph contains a directed cycle. A cycle may use several laps, accounting for $h$. Translation by $Pm_A$ preserves (4) as the target law translates by $Q$ before dilation.

**Reducing the scales to finitely many tests.** Write $D$ for the set of all positions of all rigid output rows, and $E$ for the positions of all one-point input rows, using all integer translates. Each is a finite union of rational residue classes modulo 1.

1. If $D$ is empty, the answer is yes. For each flexible row choose a small closed enlargement of its support interval, retaining strict separation in (3) across all rows and translates. At large integer $\lambda$, the source laws divided by $\lambda$ whose supports are inside one enlarged interval give a fine net in moment coordinates. More explicitly, one fixed input row translated by all integers and divided by $\lambda$ gives supports of diameter $O(1/\lambda)$, with means spaced $1/\lambda$ apart. Omitting translates that straddle the endpoints still approximates the full interval uniformly. By §1 there are rational convex combinations attaining the target moments. Do this in the disjoint intervals and extend by periodicity.
2. If $D\ne\varnothing$, decide whether some rational $\lambda>0$ satisfies $\lambda D\subseteq E$. If $\lambda=P/Q$ works, the images of any single point of $D$ plus all integers have $Q$ distinct residues, so $Q\le |E\bmod1|$. For each such $Q$ it suffices to test the numerator modulo $QH$, where $H$ clears the denominators of representatives of $D$. For each numerator use $Q$ translates of each representative. If successful, arbitrarily large scales work by adding multiples of $QH$ to the numerator. Use the corresponding singleton inputs for the rigid rows, with their masses prescribed by the target law. Fill flexible rows by the disjoint enlarged intervals as in step 1, keeping them separated from the rigid sites. For $Q$ target periods these choices repeat with the input shift $P$. This gives a yes answer.
3. Otherwise some **non-singleton** input row must contribute to a rigid output in any successful assignment. Indeed, (4) and uniqueness force the union of the contributing supports to be exactly the dilated target support. If all rigid rows used only singleton inputs we would have $\lambda D\subseteq E$. Taking any two different sites of the contributing row, their distance equals $\lambda$ times the distance of two distinct sites in the same rigid output row. All such distance ratios form a finite, effectively computed set, since translations cancel. Test each by (5) and the directed graph. If none passes, answer no.

This proves Theorem C. In degrees 3 and 4 every rigid row is a singleton. The test then reduces to inclusion of scaled periodic point sets, together with the common atom when there are no rigid rows. From degree 5 on, an actual finite-scale test can be necessary. $\square$

### Examples

For a quartic write $s=H_F(X^2)$ and $t=H_F(X^3)$. For $s>0$ the two roots of $X^2-(t/s)X-s$ have opposite signs and carry positive weights with mean zero and the given next two moments. Their distance is $\sqrt{4s+(t/s)^2}$. Every representing interval contains both roots, since they are the eigenvalues of multiplication by $X$ compressed to $\operatorname{span}\{1,X\}$ in the representing measure. Equivalently, on normalized basis $1,X/\sqrt s$, the symmetric matrix has rows $(0,\sqrt s)$ and $(\sqrt s,t/s)$. Its Rayleigh quotients lie in that interval. Thus the exact quartic interior test is
$$
 s>0,\qquad 4s^3+t^2<s^2 .
$$
For instance $16x^4+6x^2$ has $s=1/16$ and $t=0$, so represents the common quartic atom. Adding $2x$ makes $t=1/32$ and the vector is still interior. Adding $4x$ instead gives $t=1/16$, outside the region, despite the same variance. In the latter case Theorems A and B give a rigid equivalence class outside the cone of $n^4$.

For $k=5$, let $A$ have one row, the equal-mass law on $\{0,1/4\}$. Let $B$ use $\{0,1/8\}$ with the same probabilities. Step 3 forces the only possible scale from $A$ to $B$ to be 2, realized by keeping every other row. In reverse the scale would have to be $1/2$, which cannot provide an input row for each output row. Replacing $B$'s two probabilities by $1/3,2/3$ also destroys the forward comparison. This illustrates why positions alone no longer suffice in higher orders.

There are even degrees here with **no** polynomial representative. Take singleton rows at $1/8,3/8$. Any equivalent polynomial has order $k$ by (1), lies in the cone and must use a singleton, since a nonsingleton input cannot produce these rigid rows. Thus it is a point polynomial of phase $\beta$. To send $\beta+\mathbb Z$ to the two rows requires a scale taking their sites into $\beta+\mathbb Z$, so the scale is a multiple of 4 and $\beta$ is 0 or $1/2$ modulo 1. In the reverse direction the scale has denominator at most 2, and the image of this phase is a multiple of $1/4$, impossible.

In orders 1 and 2 the cone consists of just the periodic degree and the common atom. In order 1 the row constraint only fixes total mass. In order 2 every row is flexible, so step 1 suffices. More generally the conclusion that the all-flexible presentations give an atom also follows internally in any order. A flexible source row cannot contribute to a rigid target by uniqueness and support cardinality. All the nonperiodic images are therefore again all-flexible and equivalent.

### Running the finite comparison

Run `python compare.py` for exact examples and consistency checks. The function `geq(k, A, B)` expects presentations as lists of rows of rational (site, mass) pairs. It implements Theorem C using fractions and enumeration of independent supports in place of a general linear programming solver. It returns a Boolean and does not construct a transducer. Complexity may be large when denominators are large. The examples test the implementation and do not constitute a formal proof.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
