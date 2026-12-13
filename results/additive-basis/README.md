# A smaller pointwise bound for sums from an additive basis

**Vincent Zhu (research direction) and OpenAI Codex (mathematical construction and writing)**

v1 · 13 December 2026 · Written proof for review

**Novelty.** We believe the squared log-log denominator with eventual coverage is new. [Comparison with prior work, 13 December 2026](../../PRIOR-WORK.md#additive-bases)

## Main result

We propose an asymptotic basis with at most $`C\log n/(\log\log n)^2`$ ordered representations at every sufficiently large $`n`$. The [grouping argument](GROUPS.md) gives this bound by modifying two parts of the construction below. Both versions use the same external coloring theorem. The [Lean replay](VERIFICATION.md) covers one algebraic lemma.

## First bound

There is a set $`A`$ of positive integers such that for every sufficiently large integer $`n`$ the number $`r_A(n)`$ of ordered pairs from $`A`$ summing to $`n`$ satisfies

```math
         1\le r_A(n)\ll
       \frac{\log n\,\log\log\log n}{(\log\log n)^2}.
\tag{1}
```

A diagonal pair counts once. All implicit constants are absolute.

[Erdős problem 28](https://www.erdosproblems.com/28) asks whether every such asymptotic basis has unbounded representation function. Our upper bound still tends to infinity. [Asaka Astronage, Theorem L, version 1](https://hexagonmath.org/pdf/2612.00888v1#page=1) gives the earlier pointwise upper bound $`O(\log n/\log\log n)`$, also with a thinness conclusion. We make no assertion of thinness or a two-sided asymptotic. [Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/blob/c41a0102a8a2773ef101881db4fe7e5c50c23e9d/results/ruzsa-slow-bases/endpoint/solution.md) obtains two-sided estimates at that earlier rate.

The main saving comes from applying the large-deviation estimate for a bounded mean, or a small power of the scale parameter, to a **smaller collection of targets**. We group many scales in a single stage. For the two adjacent stages most binary digits have a common partition. We use different slopes there so that each possible pair of labels represents a given digit sum at most once. This allows an upper tail without a large weight on any one outcome. There is a separate problem for older stages. Bits from one old mask can now occur in several new digits. We use simultaneous projections to keep the exponential saving from the gap between stages.

We build on [Astronage, §§2–5](https://hexagonmath.org/pdf/2612.00888v1#page=3) for successive planes and prefix tests and on [Chengyi Fang and MathLab, §§4–7](https://github.com/F1Justin/MathLab/blob/f0f9d9b8d42bcefc034d34df5224a9cdb61180e1/papers/editions/erdos-66-limit/erdos-66-limit.tex) for changing digits, label lists and the separation of neighboring from distant stages. The short label uses the [progression coloring in Cinna Davis's project](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md). We use this last written theorem as an input. These recent works all report AI involvement.

## 1. Scale parameters and a partition

Use the masks of [§§1–2 of the finite construction](MASKS.md). The fixed number $`m`$ of planes will be chosen large enough for the [simultaneous projection lemma](PROJECTIONS.md). A **register** is a string of binary positions, packed in increasing order with the first bit least significant. A mask restricts its value. There will be ordinary registers, each one interval, and one special register consisting of the top interval and sometimes one other interval. We call it the free register because the mask there can depend on all the other labels.

An epoch has exponents $`L\le s<2L`$ where $`L=2^j`$. Put

```math
 d=d_j=\text{largest power of two at most }\gamma j/\log j,\quad
 w=w_j=L/d,\quad R=R_j=2^{\lfloor j/4\rfloor}.
```

Here $`\gamma>0`$ is a sufficiently small absolute constant. Begin at a sufficiently large epoch. Stage exponents in this epoch are $`s=L+iR`$ for $`0\le i<L/R`$. Write $`s^+=s+R`$ for the next exponent and use subscripts $`s`$ when needed. Thus $`s^{1/4}\asymp R`$ and $`R`$ divides $`w/4`$. The lengths $`w_j`$ stay the same or double.

At the start of epoch $`j`$, positions in $`[0,L-2w_{j-1})`$ are ordinary intervals of length $`w_{j-1}`$. All bit positions are numbered starting at zero. Begin with this partition at the first epoch. During the epoch, divide the exponent interval into $`d`$ steps of width $`w`$.

* If $`w=2w_{j-1}`$ there are $`d-1`$ pairs of successive old intervals. In each of the first $`d-1`$ steps, handle one of these pairs, in order. When $`s`$ reaches the first quarter of that step, remove the two restrictions and put the pair in the free register. At the midpoint take it out of that register and make it one new ordinary interval of length $`w`$. When $`w=w_{j-1}`$ no such changes are needed.
* At the three-quarter mark of each step, except the first step in a doubling of $`w`$, take the bottom $`w`$ bits of the top interval and make them a new ordinary interval. The top interval always ends at $`s`$.

Indeed the top length starts at $`2w`$ or $`w`$, always lies between $`w/2`$ and $`4w`$ and ends at $`2w`$ at the next boundary. The required partition at the next epoch follows. The positions temporarily removed in the first rule are called the hole. There are $`O(d)`$ ordinary intervals, each of length between $`w/2`$ and $`w`$, and the free register has length between $`w/2`$ and $`5w`$. An old ordinary interval is never split. In comparing any two stages $`t<s`$, every ordinary interval at $`t`$ is either unchanged or contained in one new register. For consecutive stages, one of the two free registers contains all noncommon positions on $`[0,t)`$ and the other is a subset there. The latter fact uses separate times for removals and additions.

## 2. The random choices

For each ordinary interval at birth choose its prime and independent random coordinate map $`G`$ as in [Masks](MASKS.md). Retain both until it disappears. In successive stages alternate types 0 and 1 by the parity of the global stage index. Use new independent plane shifts at each stage, subject to the first three zero shifts. Give each mask value its label in Masks §2 and append an independent uniform color from

```math
                        \left\lceil\exp(w/d^2)\right\rceil
\tag{2}
```

colors. All such random colors are independent. One can assign them in advance to the potential values. The total log of the number of vectors of ordinary labels is

```math
             O(d w/\log w + w/d)=o(w).                    \tag{3}
```

This uses $`d=o(\log s)`$.

For the free register of size $`B_s`$ choose a new prime by size and an independent $`G_s`$ for each stage. Give every possible vector $`\lambda`$ of ordinary labels its own independent table $`F_{s,\lambda}`$ of type 0, in these same coordinates. Here and below we use $`F`$ also for the resulting mask. The first three shifts are zero for everyone. In any given application the coordinates and the tables of a newly created register are independent of all old stages. Tables within an ordinary interval are independent conditional on its coordinates.

### The high part

Put $`H=2^R`$. Fix $`E_s\subseteq[0,10H]`$ with

```math
 [0,8H]\subseteq E_s+E_s,\qquad |E_s|\ll\sqrt{RH},\qquad
                    \max_n r_{E_s}(n)\ll R.                \tag{4}
```

For completeness, include integers $`u`$ independently with probability $`\min(1,K\sqrt{R/(u+1)})`$ for a large absolute $`K`$. Up to $`K^2R-1`$ inclusion is certain. For sums $`n`$ above this and up to $`8H`$ the disjoint unordered off-diagonal pairs have total expected successes $`\gg K^2R`$ by using the middle half of the indices. For every $`n\le20H`$ the mean number is $`O(K^2R)`$ by summing $`1/\sqrt{(u+1)(n-u+1)}`$, whose sum is bounded by splitting at $`n/2`$. Independence for distinct unordered pairs at one sum, the exponential tail in Masks §4, and a union bound give coverage and the maximum bound with probability tending to one. The size follows as well by Markov from its expectation. Fix a successful choice. On fixing the bits of $`h\in E_s`$ outside any bounded number of intervals of total length $`l`$, the number remaining is $`O(\sqrt{R\,2^l})`$ with the constant depending on the interval count. Indeed the possible sums of two such words number $`O(2^l)`$, and (4) applies.

For each $`h\in E_s`$ take a uniform independent cyclic shift $`z_{s,h}`$ on the free register. The same shift is used for every label at that $`h`$. A word $`0\le x<2^s`$ is allowed in column $`h`$ if its ordinary values pass and its free value belongs to $`F_{s,\lambda}+z_{s,h}`$ for the actual vector $`\lambda`$ of ordinary labels.

## 3. Coverage and sums within a stage

Break $`[0,s)`$ into the maximal runs of ordinary registers and the separate intervals of the free register. Let $`J_s`$ consist of the interior **starting** bit positions of these pieces. There are at most three. Use all numbers

```math
      (h+4+q)2^s+x+\sum_{l\in J_s} e_l 2^l,\qquad
      q,e_l\in\{-1,0,1\},\quad h\in E_s,                  \tag{5}
```

for allowed $`x`$. Denote this set by $`A_s`$. Every member is between $`2^s`$ and $`20\cdot2^{s^+}`$. We take $`A=\bigcup_s A_s`$.

For $`8\cdot2^s\le n<8\cdot2^{s^+}`$ choose two columns with sum $`\lfloor n/2^s\rfloor-8`$ by (4). Solve the lower $`s`$ bits separately in each ordinary run, starting at the bottom, allowing the usual carries within the run. This fixes all ordinary labels. Solve the remaining positions together as a cyclic sum in the packed free register. Such sums exist by Masks §2 for any two tables and translations. At the beginning of each piece the desired incoming carry and the one actually arriving are both 0 or 1. The former is zero at an ordinary run and is the packed carry at a free piece. On one summand choose $`e_l`$ to correct the difference. At the very end use $`q`$ to cancel the last carry. This proves coverage.

For a fixed target, fix both correction patterns in (5). The sum of the columns has $`O(1)`$ possibilities, hence there are $`O(R)`$ column pairs by (4). There are $`O(1)`$ choices of incoming and outgoing carries at piece boundaries. In each ordinary run solve in order, with a constant number of choices per register. The free register then has bounded multiplicity by Masks §§2–3. Thus

```math
                    \max_n r_{A_s}(n)\le C_1^d R .         \tag{6}
```

The same carry convention will be used across stages. We may always count descriptions for upper bounds.

## 4. The estimates across stages

For two sets $`X,Y`$ write $`r_{X,Y}(n)`$ for the number of pairs in $`X\times Y`$ summing to $`n`$. The two remaining arguments use the same random construction.

* For $`t^+=s`$, the [adjacent-stage estimate](ADJACENT.md) gives

```math
                    r_{A_s,A_t}(n)\ll w/\log w .            \tag{7}
```

* For $`t^+<s`$, put $`g=s-t^+`$. The [distant-stage estimate](DISTANT.md) gives

```math
              r_{A_s,A_t}(n)\le d^{O(d)}s/\min(g,w) .       \tag{8}
```


These estimates are uniform in $`n`$ and hold simultaneously at all sufficiently large stages for some realization. The probability bounds in the proofs are summable. One can use countably many independent choices and the first Borel–Cantelli lemma. Where an estimate assumes auxiliary events at $`t`$, we sum the probabilities of those auxiliary failures **once per old stage**. Almost surely the finitely many exceptional old stages can be dropped from $`A`$, preserving eventual coverage. Initial epochs can also be dropped. Constants in exponents such as $`O(d)`$ are independent of the small $`\gamma`$, for all sufficiently large $`s`$ depending on $`\gamma`$.

There are $`O(s^{3/4})`$ earlier stages by summing over epochs. For $`t\ge s/2`$, successive endpoints are separated by $`\gg s^{1/4}`$, so summing $`s/g`$ for $`0<g<w`$ costs $`O(s^{3/4}\log s)`$. For all other terms use $`s/w\ll d`$. Thus the total in (8) is at most $`d^{O(d)}s^{3/4}\log s`$. Since $`d\log d=O(\gamma\log s)`$, we can fix $`\gamma`$ so small that this is $`O(s^{9/10})`$. The same choice suffices in (6). The dominant term (7) is

```math
                    O\left(\frac{s\log\log s}{(\log s)^2}\right).
```

If $`s`$ is the larger of the two stage indices, then $`2^s\le n\le40\cdot 2^{s^+}`$. For large $`n`$ at most two choices of $`s`$ qualify and $`s\asymp\log n`$. Restoring both orders gives (1).

## 5. Checks and scope

The [Lean check](VERIFICATION.md) covers the two-slope implication under an integer coloring hypothesis. The infinite theorem is a written argument. Independent AI reviews of individual steps and the assembly flagged a missing qualification on the saving in the projection lemma and an invalid use of a small-set estimate on a long interval. We kept the dependence on the fixed zero bits in the projection lemma and replaced the long-interval argument by the deterministic line count in [Adjacent stages](ADJACENT.md). These checks do not constitute peer review.

Run the [finite checker](check.py) with Python 3.7 or later and assertions enabled from this directory.

~~~sh
python -B check.py
~~~

It checks 465,992 ordered pairs in the plane coverage examples, separates 488,622 potential collisions surviving the bin and parity filters with a finite test color, checks 390,625 boundary corrections and checks 992 partition states. The examples use a simple base-five coloring with too many colors for the theorem. They test the algebraic mechanism only. The schedule checks include both kinds of epoch transitions at reduced lengths.
