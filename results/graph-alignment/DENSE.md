# The best separate labeling, with or without lists

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 5 · Proposed proof

A single [canonical labeling](CANONICAL.md) fixes a representative of each graph class before seeing its partner. How much can the best possible rule improve the expected overlap? What if the user can try a list and select the best comparison after seeing both outputs?

## Models and answer

Use independent $`G(n,p)`$ inputs $`X,Y`$, $`0<p\le1/2`$, and write

```math
L=\log n,\quad h=\log(n!),\quad N=\binom n2,\quad v=p(1-p),\quad
\kappa=\frac{1-2p}{\log((1-p)/p)},\quad\kappa(1/2)=1/2.
```


A comparison pairs two rules $`A_i,B_i`$ and scores their displayed outputs by

```math
S_i=\sum_e (A_i(X)_e-p)(B_i(Y)_e-p).
```

Each rule can only relabel its own graph. Let $`V`$ be the largest achievable $`\mathbb E\max_i S_i`$. Thus $`V`$ is the gain in expected overlap over $`Np^2`$ and saves $`2V`$ edits on average. Rules are chosen before the inputs and may be computationally unbounded.

* **Paired.** Choose $`M`$ pairs of rules.
* **Cartesian.** Choose $`r`$ rules on the left and $`s`$ on the right. Compare all $`M=rs`$ pairs.

Put $`K=\min(\log M,h)`$. The following answers hold in both models with any split, even if every rule has to be canonical.

1. **One comparison.** If $`\limsup \log(1/p)/L<1`$, then $`V\sim\kappa h`$. The same single canonical rule on both sides suffices.
2. **Small tilts.** Under the same density condition, if $`K=o(Np^2)`$ then

```math
V=(1+o(1))\left(\kappa h+v\sqrt{2NK}\right).
```

In particular this covers **every** list size if $`np^2\gg L`$. At $`p=1/2`$ the crossover between the two terms occurs at $`K\sim4L^2`$. The optimal expected gain among families of fixed permutations of the original labels is asymptotic to the square root term when $`K\to\infty`$.

See [the sparse list theorem](LABEL-SPARSE.md) for fixed exponents above $`1/2`$ and [the boundary case](LABEL-BOUNDARY.md) for $`p=n^{-1/2+o(1)}`$. For one comparison the first assertion already follows from the second. We give the construction in detail because the two gains in the second assertion can be attained **simultaneously**.

## A product inequality

For a single comparison the two outputs have independent laws with densities $`f,g`$ relative to product Bernoulli measure, bounded by $`e^h`$ by [the preimage argument](CANONICAL.md). We use a one-coordinate inequality. For independent Bernoulli $`p`$ bits $`U,W`$, $`Z=(U-p)(W-p)`$ and small $`a>0`$,

```math
\mathbb E f(U)g(W)e^{aZ}\le
\|f\|_d\|g\|_d\,\exp((1+O(\sqrt a))a^2v^2/2),\qquad
1-1/d=q=\kappa a(1+C\sqrt a)/2.
```

Here $`C`$ is an absolute constant chosen large enough, norms use the Bernoulli measure, and $`f,g`$ are arbitrary nonnegative functions on one bit. Constants are uniform in $`p`$.

Normalize the two means to one, omitting zero functions. Under the resulting independent laws write $`x,y`$ for the success probabilities and $`b=x-p,c=y-p`$. Taylor expansion with $`|Z|\le1`$ and $`\log(1+t)\le t`$ gives the upper bound on the log of the left side

```math
abc+\tfrac12(1+O(a))a^2(v+|b|)(v+|c|).
```

Indeed $`\mathbb E_x(U-p)^2=v+(1-2p)b`$. The product is at most $`(1+O(\sqrt a))v^2+O(a^{-1/2})(b^2+c^2)`$ by Young's inequality. Use $`bc\le(b^2+c^2)/2`$ and [the sharp Bernoulli inequality](CANONICAL.md) $`b^2\le\kappa d_p(x)`$, where $`d_p`$ denotes binary divergence from $`p`$. Finally $`\log\|f\|_d\ge q d_p(x)`$ by Jensen under the tilted law, and likewise for $`g`$.

This inequality raises the exponential factor to the $`N`$th power on the product space. Apply it to the last bits with the other coordinates fixed, then apply induction to the resulting two functions of the remaining coordinates given by the last-bit norms. The $`d`$-norms nest exactly. For each output law the full norm is at most $`e^{qh}`$ by the density bound and normalization. Summing exponentials over the comparisons and applying Jensen gives

```math
V\le \frac{\log M+2qh}{a}+(1+O(\sqrt a))aNv^2/2.
```

When $`M>n!`$ use all $`n!`$ fixed relative permutations instead, since these include the maximum possible score. Now take $`a=\sqrt{2K/(Nv^2)}`$ when $`K>0`$, and take $`a\downarrow0`$ otherwise. This proves the desired upper bound. For fixed permutations the two densities are identically one and the $`2qh`$ term vanishes.

## Preparing one biased labeling

It suffices to work along subsequences on which $`\alpha_n=\log(1/p)/L\to\alpha<1`$ and $`p`$ has a limit. We construct a relabeling on each input independently, with some fixed common design. Leave a set of $`N'=(1+o(1))N`$ **bulk** coordinates unused in selecting the labels. The output bits on these coordinates are still independent Bernoulli bits independent of all the other output bits. In addition there will be a permutation group preserving this coordinate set and the mean vector of the other bits. This lets us use lists later.

### Case 1. Subpolynomial inverse probability

Suppose $`\alpha=0`$. Fix $`0<\eta<1/4`$. Choose a fixed $`x`$ above the limiting $`p`$, allowing $`x=1`$, such that

```math
(x-p)^2/d_p(x)\ge (1-\eta)\kappa
```

eventually. Use $`x=1`$ for limit zero, one minus the limit for an interior limit below $`1/2`$, and a fixed $`x`$ sufficiently close to $`1/2`$ from above for limit $`1/2`$. Put

```math
k=\lfloor(1-\eta)L/d_p(x)\rfloor,\qquad b=\lfloor n^{\eta/4}\rfloor.
```

Here $`k\to\infty`$ and $`k=O(L)`$. Reserve $`\lfloor\sqrt n\rfloor`$ fixed anchors. Split the remaining output positions into blocks of size $`b`$ with a possible remainder. For each full block independently choose a uniform $`k`$-subset of anchors as common design. For each input, fill the block from unassigned nonanchors, preferring vertices with exactly $`\lfloor kx\rfloor`$ edges to this subset. Use a fixed order for ties and fill any shortfall in the same fixed order. Randomly permute within each full block independently. Use all pairs of nonanchors as bulk.

We check that only $`o(n)`$ positions fail the preference in expectation over design and input. With high probability, for every nonanchor row and every two different such rows, the empirical frequencies of the bit patterns over anchors differ from their product probabilities by at most $`n^{-1/8}`$, by Hoeffding and a union bound. Each product probability is $`n^{-o(1)}`$. On this event, condition on the entire graph and previous blocks, revealing the next design only now. On any one or two rows, sampling the ordered $`k`$ distinct anchors gives probability $`1+o(1)`$ times the independent product probability for **every** specific pattern. At each step the frequency changes by at most $`O(k/\sqrt n)`$ and the relative errors summed over $`k`$ steps tend uniformly to zero.

Thus single and double preference probabilities are $`(1+o(1))\rho`$ and $`(1+o(1))\rho^2`$, where

```math
\rho=\Pr(\operatorname{Bin}(k,p)=\lfloor kx\rfloor)=n^{-1+\eta+o(1)}.
```

The last estimate follows from the binomial mass formula, with rounding error $`O(\log(k+1)+\log(1/p))=o(L)`$ in the log. With at least $`n^{1-\eta/4}`$ choices left the mean count is much larger than $`b`$ and the variance is little-oh of its square. Chebyshev gives a uniform $`o(1)`$ probability of shortfall. Summing over blocks and allowing all late positions proves the estimate.

Fix a design with $`o(n)`$ expected failures. The edges from each full block to its specified anchors form $`(1+o(1))nk`$ marked coordinates over all blocks. Their average probability is $`x+o(1)`$ by construction. Thus the sum of squared biases on nonbulk coordinates is at least $`(1-o(1))nk(x-p)^2`$ by Cauchy–Schwarz. This reaches $`(1-O(\eta)-o(1))\kappa h`$. Permutations within each full block preserve the output means.

### Case 2. Polynomial inverse probability

Suppose $`0<\alpha<1`$. We need a fixed finite simple graph $`F`$ with $`e(F)/|F|`$ arbitrarily close to $`1/\alpha`$ from below, where $`|F|`$ counts vertices, and

```math
|J|-\alpha e(J)>1
```

for every subgraph $`J`$ on at least two vertices. Here is a construction.

Choose a rational $`D=k+\theta`$ just below $`1/\alpha`$ with $`k\ge1`$ integral and $`0\le\theta<1`$. On a cycle of length a multiple of the denominator, at least three, put $`k-1+\lfloor(i+1)\theta\rfloor-\lfloor i\theta\rfloor`$ loops at vertex $`i`$ (zero-based). Charge the edge to its successor by the fraction $`\{(i+1)\theta\}`$ at $`i`$ and the rest at the successor. Charge loops locally. The total at each vertex is $`D`$.

Replace each vertex by $`R`$ vertices, and each oriented base edge, including each loop, by an independent uniform perfect matching between its endpoint fibers via a uniform permutation of $`[R]`$. Forget orientations while retaining multiplicities. The charges still total $`D`$ per vertex. For any fixed $`g`$, the expected number of cycles of length less than $`g`$ is bounded independently of large $`R`$, counting loops and pairs of parallel edges. Indeed a length $`\ell`$ cycle has a bounded number of base walks with edge identities and orientations, and $`O(R^\ell)`$ choices of lift indices. Distinct lifted edges impose $`\ell`$ distinct permutation constraints, with probability zero if inconsistent and otherwise $`O(R^{-\ell})`$ by falling factorials. Delete one edge per short cycle in a realization with bounded count. This leaves density arbitrarily close to $`D`$ and all subgraph densities at most $`D`$ by the charges. A subgraph with a cycle has $`e(J)/(|J|-1)\le Dg/(g-1)`$, while a forest has ratio at most one. Choose $`g`$ large enough, then $`R`$ large.

Choose fixed small $`\delta>0`$ so that the strict inequalities still hold with $`\alpha/(1-\delta)`$. Split inputs into groups of size $`m=\lfloor n^{1-\delta}\rfloor`$, ignoring a final remainder. For every fixed $`\epsilon>0`$, with high probability every subset of size at least $`\epsilon m`$ in each group contains a copy of $`F`$. Indeed the normalized Janson sum for injections into such a subset, including the diagonal, is at most

```math
C_{F,\epsilon}\sum_{J\subseteq F,\ e(J)>0} m^{-|J|}p^{-e(J)}
=O(m^{-1-\xi})
```

for some $`\xi>0`$. Coincident vertices cost a factor $`O(1/m)`$ each, and shared edges save one probability factor each. This gives failure probability $`\exp(-\Omega(m^{1+\xi}))`$ as in [the sparse matching proof](README.md), enough for the union bound.

Pack disjoint copies greedily using only within-group edges. Assign copies to fixed slots of $`|F|`$ vertices each in their prescribed order. Fill missing slots and remaining positions in fixed order, without consulting cross-group edges. Shuffle whole slots uniformly within each group, preserving internal order. All but $`o(n)`$ vertices belong to completed copies in expectation by letting $`\epsilon`$ decrease. Cross-group edges are the bulk, treating any remainder as its own group. On the marked copies of $`F`$ the average edge probability tends to one. The sum of squared biases is therefore at least $`(e(F)/|F|-o(1))n`$, arbitrarily close on this scale to $`\kappa h\sim n/\alpha`$. The slot permutations preserve the means.

## Adding the independent bulk gain

For both constructions let $`\mathcal G`$ be the product of the stated within-block or within-group permutation groups, fixing unused positions. For a uniform element and any fixed $`q>0`$,

```math
\Pr(\text{at least }qn\text{ fixed vertices})\le \exp(-\Omega_q(h)).
```

Indeed a positive fraction of all slots must be fixed, where a slot means a single vertex in Case 1. There are $`O(n)`$ slots in total, each factor permutes a polynomial number $`b'`$ of slots, and specifying $`\ell`$ fixed slots in it costs at most $`(e/b')^\ell`$ by the falling factorial bound. The number of choices is at most $`2^n`$.

For $`K=o(h)`$ and $`K\to\infty`$, draw the two lists independently and uniformly from $`\mathcal G`$, with replacement. Each relative permutation is uniform and any two different comparisons give independent relative permutations, even when they share one side, by conditioning on that side. The paired model can use a Cartesian list with one side of length one. We claim there are fixed lists for which the expected maximum on the bulk is at least

```math
(1-o(1))v\sqrt{2N'K}.
```


Here are the details of adapting [the dense second moment proof](THRESHOLD.md). Use level $`t v\sqrt{2N'K}`$ for fixed $`0<t<1`$. The single success probability is $`\exp(-t^2K+o(K))`$ by the same tilt since $`K=o(N'p^2)`$. The joint success probability for two relative permutations agreeing on $`F'`$ bulk edges is at most

```math
\exp\{-2t^2K/(1+F'/N')+o(K)\}.
```

Only invariance of the coordinate set is needed for the conditional variance computation. If the permutations agree on $`qn`$ vertices then $`F'\le q^2N+n/2`$, allowing transpositions. In the second moment ratio the diagonal is negligible. For fixed $`\gamma>0`$ the contribution at $`q\ge\gamma`$ is negligible by the preceding fixed-vertex bound. At $`q<\gamma`$ the total contribution, averaging directly over the agreement fraction, is at most $`\exp(O(\gamma^2)K+o(K))`$. Letting $`\gamma`$ decrease gives a ratio $`\exp(o(K))`$, hence success probability at least $`\exp(-o(K))`$ for some fixed lists.

For these lists use the uncentered bulk maximum. Its expectation is at most $`N'p^2+O(v\sqrt{N'K})`$ by the single-score exponential bound. The common centering fluctuation exceeds any fixed positive fraction of $`v\sqrt{N'K}`$ in absolute value with probability $`\exp(-\Omega(K))`$ by Bernstein. A fixed relative shortfall on that scale in the expectation would therefore violate the [self-bounding upper tail](THRESHOLD.md), since $`(v\sqrt{N'K})^2/(N'p^2)\gtrsim K`$. Let $`t`$ increase to one.

Select the comparison maximizing just the bulk, breaking ties by index. This choice is independent of the other coordinates. The expected centered contribution from those coordinates for **each** comparison is the same sum of squared biases, since the two inputs are independent and the permutations preserve the means. This proves addition of the two terms. If $`K`$ stays bounded, the square root term is $`o(\kappa h)`$, since $`v/\kappa`$ is bounded and $`\sqrt N/h\to0`$.

When $`K/h`$ stays bounded below, the bias term is negligible in the small-tilt range. Indeed $`K=o(Np^2)`$ then implies $`np^2/L\to\infty`$. Use uniform permutations of all vertices and the [full dense proof](THRESHOLD.md), along a subsequence with $`K/h`$ convergent. Its second moment needs only pairwise independence. If $`rs>n!`$, one may shorten the two lists to have product between $`n!/2`$ and $`n!`$ by taking first $`\min(r,n!)`$ on the left and dividing $`n!`$ by this number, rounding down, on the right. This also proves the assertion for fixed permutation families on the original labels, using the same full group for smaller $`K\to\infty`$.

## Making the rules canonical

So far the algorithms can start from ordinary labeled inputs and use private randomness. To get deterministic canonical rules, for each isomorphism class independently preselect a uniform labeled representative and all private random choices for that input. Use this table for both sides, with any side-specific choices included. For different classes this exactly reproduces the joint law averaged over tables, since the original laws are invariant. The chance of equal classes is at most

```math
n!(p^2+(1-p)^2)^N
```

by a union bound, negligible even after multiplication by $`2N`$ under the density assumption. Some fixed table therefore achieves the desired expectation up to negligible error. For one comparison use the very same construction and randomness table on both sides. This finishes the proof.
