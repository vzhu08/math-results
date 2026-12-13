# Exactly when the enlarged range works

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This written proof has no Lean formalization. The [companion example](README.md) answers the yes/no question and is independently formalized. The proof here uses the same representation convention and the same regularity assumptions as in the [problem following Táfula's Theorem 1.4](https://arxiv.org/pdf/2405.01530v3#page=3). The independent model is classical. The main point is to keep the present scale separate from high counts inherited from earlier scales.

## Statement

Let $h\ge 2$ and $\mathbf b=(b_1,\ldots,b_h)$ be fixed positive integers with $\gcd(\mathbf b)=1$. Suppose $f$ is positive and locally integrable on $[1,\infty)$, with
$$
 (x\log x)^{1/h}\ll f(x)\ll x,\qquad
 g(x):=\int_1^x f(t)\frac{dt}{t}\asymp f(x).
$$
Write $F_k(x)=f(x)^k/x$ and $M_k(x)=\sup_{x_0\le t\le x}F_k(t)$ for a sufficiently large fixed $x_0$. The following are equivalent.

1. There is a set $A\subseteq\mathbb Z_{\ge0}$ with $r_{A,\mathbf b}(n)\asymp F_h(n)$ for all sufficiently large $n$.
2. Such a set can be chosen with $|A\cap[1,x]|\asymp f(x)$ as well.
3. $M_{h-1}(x)\ll F_h(x)$.

The lower cutoff avoids assumptions about essential or pointwise bounds on any initial interval. Once it is in the regular range its exact value has no effect. In fact the representation bounds in 1 already force the counting estimate. The upper estimate below does not require gcd one. That hypothesis is used only for the lower bound.

## 1. Necessity

We use the following consequence of the integral hypothesis, also used in [Táfula, Lemma 2.1](https://arxiv.org/pdf/2405.01530v3#page=5). For some $0<\theta\le \eta$ we have, uniformly when $y\ge x\ge x_0$,
$$
 (y/x)^\theta\ll f(y)/f(x)\ll (y/x)^\eta.                 \tag{4}
$$
Indeed $g'/g\asymp1/x$ almost everywhere. Integrate the two inequalities for $\log g$ and use $g\asymp f$ at the endpoints. We may decrease $\theta$ to at most one. In particular $F_k(t)\asymp F_k(x)$ on fixed ratio intervals, and $\sum_{x_0\le m\le x} F_k(m)\ll f(x)^k$ by summing dyadic intervals.

Suppose 1 holds. Let $B=\sum_i b_i$. Put $A_0(x)=|A\cap[0,x]|$. All tuples with entries $\le x$ contribute to sums $\le Bx$. Conversely every tuple with sum $\le x$ has all entries $\le x$. Hence
$$
 f(x)^h\ll\sum_{x/2\le n\le x}r_{A,\mathbf b}(n)
 \le A_0(x)^h\le \sum_{0\le n\le Bx}r_{A,\mathbf b}(n)\ll f(x)^h.
$$
This proves the counting estimate. Also representing $\lfloor x\rfloor$ gives a member $a\in A$ with $x/(2B)\le a\le x$ for all large $x$.

For any $x_0\le t\le x$, at least one sum $s\le Bt$ has $\gg f(t)^{h-1}/t$ representations using the first $h-1$ coefficients and elements up to $t$. Append $a$ in the last coordinate. Every resulting tuple represents $s+b_h a\asymp x$, whose count is $O(F_h(x))$ by (4). This proves 3, enlarging $x_0$ if needed.

## 2. Random set and the lower bound

Choose integers $m\ge x_0$ independently with probabilities
$$
 p_m=\min(1,K f(m)/m)
$$
and omit smaller integers. Here $K\ge1$ will be fixed sufficiently large. Write $p_m=0$ at omitted indices. We have $\sum_{m\le n}p_m\asymp_K f(n)$ by (4), using also $f(n)\ll n$ for the lower bound on $[n/2,n]$. The usual Bernoulli tail bounds and Borel–Cantelli give $A_0(x)\asymp_K f(x)$ almost surely.

Choose pairwise disjoint fixed intervals $I_i\subset (0,1)$ around distinct positive coordinates of a point on $\sum_i b_i u_i=1$. There are $\asymp n^{h-1}$ solutions with $m_i/n\in I_i$. To see the lower bound, narrow the first $h-1$ intervals so the last coordinate always lies in its interval. Choose residues of the first $h-1$ coordinates modulo $b_h$ giving the right sum modulo $b_h$. This is possible by gcd one. Each residue has $\gg n$ representatives in its interval. A solution in this box is identified by its unordered set of vertices, since the intervals are disjoint.

Write $P=\min(1,K f(n)/n)$. The relevant probabilities are between constant multiples of $P$ uniformly in $K$. Let $Y$ count selected solutions in this box and let $\mu=\mathbb EY$. Then $\mu\asymp n^{h-1}P^h$. Two different solutions sharing precisely $j$ variables, $1\le j<h$, give a total joint contribution at most
$$
 O(n^{2h-j-2}P^{2h-j})=O(\mu^2/(nP)^j),
$$
by fixing the common entries and solving the two equations separately. Thus the sum $\Delta$ over ordered intersecting distinct solutions is $O(\mu^2/(nP))$. By [Janson's lower-tail inequality, Theorem 8.2.2 in Zhao's notes](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=127),
$$
 \Pr(Y\le\mu/2)\le \exp(-\mu^2/(8(\mu+\Delta)))
       \le \exp(-c\min(\mu,nP)).
$$
Here $nP$ grows at least as a positive power of $n$. When $P<1$, $\mu\gg K^h F_h(n)\gg K^h\log n$ with constants independent of $K$. When $P=1$, $\mu\gg n^{h-1}$. We can therefore make the probabilities summable with one fixed $K$. Since $\mu\gg F_h(n)$ in either case, the lower bound follows almost surely.

## 3. Two elementary probability estimates

We give the upper estimates explicitly. Vertices have independent Bernoulli choices. A finite collection of nonempty edges, each of size at most $h$, carries nonnegative deterministic weights $w_e$. Combine copies with identical vertex sets. For a set $S$ define
$$
 D(S)=\sum_{e\supsetneq S}w_e\prod_{v\in e\setminus S}p_v,\qquad
 Z=\sum_e w_e{\bf1}_{e\ \mathrm{selected}}.
$$
Only strict extensions occur in $D(S)$. In particular $D(\varnothing)=\mathbb EZ$. We use $n$ as a size parameter with fixed $h$.

**Small extension sums.** Suppose all $w_e\le C W$ and all $D(S)\le C n^{-\gamma} W$, including the empty set, for a fixed $\gamma>0$. Then for any fixed $L>0$,
$$
                 \Pr(Z>C_L W)=O_L(n^{-L}).                \tag{5}
$$
The constants may depend on $C,\gamma,h$. Take an integer $q>L/\gamma$. Count ordered lists of $q$ selected edges in which each adds at least one new vertex, with weight the product of the edge weights. Given a prefix with vertex union $U$, the sum of weights times the probabilities of the additional vertices for possible next edges is at most
$\sum_{S\subseteq U,\ |S|<h}D(S)\ll_{q,h} C n^{-\gamma}W$,
by sorting according to $e\cap U$. Iterating bounds the expected list weight by $(C' n^{-\gamma} W)^q$. If $Z>(1+2^{qh}C)W$, after any such prefix at most $2^{qh}CW$ selected weight is contained in $U$. Hence at least $W$ is available at every step and the list weight is at least $W^q$. This proves (5).

**Unit weights.** Suppose there are at most $n+1$ vertices, $w_e=1$, $W\ge\log n$, $\mathbb EZ\le C W$ and $D(S)\le C n^{-\gamma}W$ for every **nonempty** $S$. Then
$$
                   \Pr(Z>C'_L W)=O_L(n^{-L}).             \tag{6}
$$
If $W\ge n^{\gamma/2}$, take $q=\lceil\log n\rceil$ and expand $\mathbb EZ^q$ over all ordered lists, now allowing repetitions. At each step there are $O_h((1+qh)^h)$ contained choices. The noncontained choices have total conditional contribution at most $CW+O_h((1+qh)^h C n^{-\gamma}W)$, by the same intersection calculation. Thus $\mathbb EZ^q\le(C''W)^q$ with a fixed $C''$, and Markov proves (6).

For $W<n^{\gamma/2}$ assume the ambient vertex set has at most $n+1$ elements, as in all uses below. For each vertex $v$, delete $v$ from all edges containing it, omitting empty remainders. These edges are distinct. Their extension sums, including at the empty set, are $D(S\cup\{v\})$ for $S$ disjoint from $v$. Apply (5) with scale one and exponent $\gamma/2$. A union bound gives maximum degree $O_L(1)$ in the selected hypergraph, except with probability $O_L(n^{-L})$, allowing one additional singleton per vertex. If the maximum degree is at most $d_0$, a greedy matching has size at least $Z/(h d_0)$. The probability of a selected matching of size $s$ is at most $(\mathbb EZ)^s/s!\le(eCW/s)^s$ by independence on disjoint edges. Taking $s$ a sufficiently large constant times $W$ rounded up proves (6).

These estimates also apply conditional on the outcomes of any disjoint set of previously exposed vertices, provided the displayed hypotheses hold for the resulting edges and weights with uniform constants.

## 4. An upper bound retaining only the necessary earlier scales

For **every** $1\le k\le h$ and each fixed tuple of $k$ positive integer coefficients $\mathbf a$, we prove, almost surely,
$$
 r_{A,\mathbf a}(n)\ll_{\omega,\mathbf a}
 V_k(n):=\log n+F_k(n)+M_{k-1}(n),                         \tag{7}
$$
where the constant is allowed to depend on the realization $\omega$. Use $M_0(n)=1/x_0$ and increase $x_0$ so $f\ge1$ there. For fixed $k$ it suffices to consider distinct entries. Indeed sorting equalities into set partitions replaces the coefficients by the sums within blocks. Counts for smaller numbers of distinct entries are covered by induction, since $V_j(n)\ll V_k(n)$ for $j<k$. For $k=1$ there is at most one solution. Work simultaneously over countably many fixed coefficient tuples.

Fix $0<\delta<1/(4h)$. Entries below $m=n^{1-\delta}$ are called small for this argument. For $m\le v\le n$, (4) gives $p_v\ll_K n^\delta f(n)/n$. Also $p_v\ll_K f(n)/n$ if $v\ge c_0 n$ for a fixed $c_0>0$.

**All entries large.** Use one unit edge per distinct unordered vertex set that gives a solution in at least one order. This loses a factor at most $k!$ in the upper bound. Since some entry is $\gg_{\mathbf a} n$, we can force that entry from the equation and sum all other probabilities without restriction. This gives expectation $O(F_k(n))$. In the strict extension sum for $r\ge1$ prescribed vertices we may force one of the remaining large entries and sum the rest. Allowing all placements costs only a fixed factor. For $1\le r<k$ this gives
$$
 D(S)\ll n^\delta \frac{f(n)^{k-r}}{n}
          \ll n^{\delta-1/h} F_k(n).                 \tag{8}
$$
At $r\ge k$ there are no strict extensions. Apply (6) with $W=V_k(n)$ and $L=3$.

**Some small entries.** Fix the positions occupied by the $\ell$ large entries. On a tail $1\le\ell<k$ because the entire sum cannot come from small entries. Expose only the small variables first. Give each unordered $\ell$-set of large vertices the weight equal to its number of completions, counting all assignments to the large positions and all allowed ordered small tuples. Only vertices at most $n$ need be considered. Conditional on this exposure the weights are deterministic.

For each integer constant $C_0\ge1$ restrict to the following event on the small variables alone.
* The number selected below $m$ is at most $C_0 f(m)$.
* For the coefficients on the small positions, all sums $0\le s\le n$ using just these selected vertices have counts at most $C_0 V_k(n)$.

Almost surely these conditions hold eventually for some integer $C_0$. Indeed the counting estimate and induction for the full random set suffice, since for $x_0\le s\le n$ and $j<k$,
$$
        V_j(s)\le \log n +2 M_{k-1}(n).
$$
A finite initial range of $s$ has bounded counts. The two restrictions thus hold on a tail with a random constant, although the event used for each fixed $n,C_0$ is measurable before exposing the large variables.

Every weight is now $\le\ell!C_0 V_k(n)$. Some large entry is $\gg_{\mathbf a} n$. Force one such entry, sum probabilities for the other large ones and use the first restriction to bound the number of possible small tuples. This gives
$$
 \begin{aligned}
 D(\varnothing)&\ll \frac{f(n)}n f(n)^{\ell-1}f(m)^{k-\ell}
                 \ll n^{-\theta\delta} F_k(n),\\
 D(S)&\ll n^\delta\frac{f(n)}n f(n)^{\ell-r-1}f(m)^{k-\ell}
                 \ll n^{\delta-1/h} F_k(n)\qquad (1\le r=|S|<\ell).
 \end{aligned}
$$
The second estimate uses an arbitrary remaining large entry. For larger $r$ the strict extension sum vanishes. Thus (5) applies with $W=V_k(n)$, $L=3$, and $\gamma=\min(\theta\delta,1/h-\delta)>0$.

For each fixed $C_0$, integrate the conditional failure bound over its small-variable event. The resulting probabilities are summable. Apply Borel–Cantelli and intersect the probability-one conclusions over the positive integers $C_0$. This proves the upper estimate for the actual random constant. There are only finitely many positions and partitions for a given $\mathbf a$. This completes the induction.

At the top order (7) uses $F_h(n)$ itself at the present scale and only $M_{h-1}(n)$ from earlier scales. Replacing the former by $M_h(n)$ would lose the conclusion. Condition 3 and $\log n\ll F_h(n)$ imply $V_h(n)\ll F_h(n)$. Together with the lower bound this proves 2 and hence all three equivalences.

## 5. Failure for each $h\ge3$

For example let $a=(1+1/(4h))/h$, $\theta_0=1/(2h)$ and $u_{i+1}=u_i^{4h}$ starting with $u_0=2$. Take
$$
 f(x)=\max\left(x^a,\ \sup_i\min(u_i^{1-\theta_0} x^{\theta_0},x^2/u_i)\right).
$$
The same scaling argument as in the [ternary example](README.md) gives (1) of that note, with growth exponents $\theta_0$ and $2$. We have $f(u_i)=u_i$. At $x=u_i^{2h}$ the peaks through $i$ contribute at most $u_i^{1+(2h-1)\theta_0}\le x^a$, and later ones at most 1. Thus $F_h(x)=x^{1/(4h)}=u_i^{1/2}$ while $M_{h-1}(x)\ge u_i^{h-2}$. This violates 3.

The proof also shows why this obstruction disappears under the hypotheses of Táfula's increasing-target Theorem 1.3. When $F_h$ is increasing, $F_{h-1}(t)=F_h(t)/f(t)\le F_h(x)$ for $x_0\le t\le x$.

**Scope.** The equivalence concerns estimates up to constant multiples. Asymptotic equivalence with ratio tending to one is a different question. The only part of this range problem checked here in Lean is the explicit counterexample in the companion note.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
