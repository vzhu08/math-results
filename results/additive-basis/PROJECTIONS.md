# Simultaneous projections for a bounded number of registers

Vincent Zhu (research direction) and OpenAI Codex (construction and proof). 13 December 2026.

The difficulty is that one old set of digits can occupy pieces of several new registers. Its projections on individual registers need not be thin. This note proves a bound on the **joint** tests. We use the notation and single-register estimates of [Masks](MASKS.md).

## 1. Inputs

Let $`s\to\infty`$, $`\sqrt s\ll w\le s`$. There are at most $`k`$ registers for a **fixed** $`k`$, with sizes $`P_i`$ powers of two. For fixed $`0<c<C`$ suppose

```math
           cw\le\log P_i\le Cw .
```

We take $`m`$ a sufficiently large constant depending on these bounds and $`k`$. In particular, $`cw/(3m)\le\log p_i\le Cw/m`$. Let $`D`$ be a set of tuples of register values. In each register $`i`$ split the bits into four disjoint groups, preserving their positions.

* The first group has at most $`s^{O(1)}\sqrt{P_i/(U_i H_i Z_i)}`$ possible words $`R_i`$. There is a label on each such word. The number of label vectors is $`\exp(o(w))`$.
* The $`U_i`$ possible strings in the second group come from **one** choice $`f`$ in a set $`F_{\lambda,h}`$ on the joint positions, where $`\lambda`$ is the label vector and $`h`$ is the word in the third group. Allow additional outside labels as parameters. Unless fixed, they specify separate tests.
* The third group has capacity $`H_i`$. The joint word $`h`$ has $`\exp(o(w))`$ possibilities. With its bits outside $`J`$ fixed, at most $`s^{O(1)}\sqrt{H_J}`$ choices remain, for every subset $`J`$ of registers. Here $`H_J=\prod_{i\in J}H_i`$, and similarly for other capital letters. Empty products are 1.
* The last group has capacity $`Z_i`$ and is fixed to zero.

The set $`D`$ consists of all such choices. We always bound the count on this full set before restricting it further. For a subset $`J`$ let $`I`$ be the complementary subset. The following assumptions on the second group hold for every $`J`$.

1. With its $`I`$-bits fixed and for a specified $`\lambda,h`$, the number of $`f`$ is at most

```math
              s^{O(1)}(1+\sqrt{U_J/U_I}).
\tag{1}
```

2. When $`U_J<e^{-\delta w}U_I`$, fixing its $`I`$-bits leaves at most a **constant** number of triples $`(\lambda,h,f)`$ over all labels and third-group words. Here $`\delta=D_0/m`$ with $`D_0`$ a sufficiently large constant depending on $`c,C,k`$.

In particular, in any slice obtained by fixing the full register values on $`I`$, the number of remaining tuples is at most

```math
                     s^{O(1)}\sqrt{P_J/Z_J}.
\tag{2}
```

In fact one can first choose the first-group words, then $`h`$, then use (1), since the labels are now fixed. The bound includes a further factor $`U_J^{-1/2}+U_I^{-1/2}`$ before replacing it by 2.

## 2. Projection lemma

Take independent random $`G_i`$ as in Masks, independent of $`D`$. After a translation and reflection as in Masks §3, allow in each register one of these requirements.

| Requirement | Exponent |
|---|---:|
| No constraint | $`b(0)=m`$ |
| Specified three-plane prefix | $`b(3)=m-6`$ |
| Specified $`a`$-plane prefix for $`4\le a<r`$ | $`b(a)=m-a-1-1/8`$ |
| Specified $`r`$-plane prefix and success for a given suffix trial | $`b(r)=0`$ |
| Specified full register value | 0 |

Use the word **fixed** for the last row only. Work within one choice of injective pieces from Masks §3, absorbing the bounded number of pieces into the estimates. The terminal trial can be any of the possible vectors of shifts. In particular the successful points in that prefix meet any line at most six times.

With probability $`1-e^{-\Omega(w)}`$, for all these requirements and all offsets at once, the count is at most

```math
                     s^{O(1)}\prod_{i\in J}p_i^{b(a_i)},       \tag{3}
```

where $`J`$ is the set of nonfixed registers. If every nonfixed register is terminal (row four), the coefficient $`s^{O(1)}`$ can be replaced by a constant. There is also a version with a saving. Designate one register $`*`$ in $`J`$ with requirement 0 or 3. Then the right side of (3) may be multiplied by

```math
                  Z_*^{-1/2}+e^{-\kappa w}                   \tag{4}
```

for a sufficiently small constant $`\kappa>0`$. All three conclusions hold for $`\exp(o(w))`$ input sets supplied in advance.

### Small prefix lengths

We explain the choice of constants. Choose $`D_0`$ first. Choose a constant $`A`$ so large that

```math
                  c(A-4)/3> 6 k C+4D_0+10 .
```

Choose $`\epsilon>0`$ sufficiently small compared to $`c`$. Finally take $`m`$ so large that $`A<r`$, $`2kAC/m<\epsilon/10`$ and $`m`$ dominates the preceding constants.

Suppose first that all nonfixed prefix lengths are at most $`A`$. Project via independent unconditioned uniform linear maps and let $`Q=\prod_{i\in J}p_i^{2a_i}`$. For any fixed set $`E`$ on these registers the expected sum, over the $`Q`$ possible outputs, of squared deviations of the fiber sizes from $`|E|/Q`$ is at most

```math
         \sum_{i\in J}|E|\,\max_z |\{x\in E:x_i=z\}| .
\tag{5}
```

Indeed, pairs differing on every coordinate have probability exactly $`1/Q`$ of agreeing in projection. The bound covers all other pairs, including identical tuples. Conditioning on invertibility costs a constant. Whenever $`E`$ is contained in a slice or is a piece as below, the right side is at most $`s^{O(1)}P_J e^{-cw/2}`$ by (2), also applied with one further fixed register. Thus each error is at most $`\sqrt{P_J} e^{-cw/10}`$ except on an event of probability at most $`s^{O(1)}e^{-3cw/10}`$. Offsets and global sign changes only permute the bins.

Here are the details ensuring uniformity over the slices. It is enough to count distinct sets of remaining tuples, ignoring repetitions of the fixed outside coordinates.

* If $`U_I\le e^{\epsilon w}`$ there are at most $`\exp(\epsilon w+o(w))`$ slices to check. Outside first-group words affect the inside only by their labels, outside third-group values have at most $`\exp(o(w))`$ possibilities and the outside second-group values have at most $`U_I`$ possibilities.
* If $`U_J\le e^{\epsilon w}`$, partition any slice by the full labels, the full $`h`$ and the second-group values on $`J`$. Each nonempty piece is a product of the indicated first-group label classes with fixed remaining bits. There are at most $`\exp(\epsilon w+o(w))`$ distinct such pieces over all slices. They satisfy the bounds for (5) directly by the first-group size estimates. Apply (5) to the pieces, adding the main terms exactly for each slice. The total error is exponentially small on the scale $`\sqrt{P_J}/Q`$.
* Otherwise (2) itself, retaining the extra factor, gives $`2s^{O(1)}\sqrt{P_J/Z_J}\exp(-\epsilon w/2)`$. This pays for $`Q`$ without any projection estimate.

In the first two cases the main term is bounded by (2) divided by $`Q`$. The resulting estimates imply (3) and (4) since $`b(a)\ge m-2a`$ for the allowed lengths. In taking upper bounds one may use the whole slice before splitting into injective pieces, or project each piece separately. For the whole slice the preliminary reduction $`\pi`$ has bounded multiplicity in each register, which only changes the constant in (5) with the fiber maximum taken over reduced values.

### Large prefix lengths

Suppose some nonfixed length is greater than $`A`$. We count distinct triples on $`J`$ drawn from individual slices, requiring the three projections in **each** register of $`J`$ to be noncollinear before the random map. In the case $`U_J\ge e^{-\delta w}U_I`$, an upper bound on the number over all slices, before this noncollinearity test, is

```math
 \exp(o(w))\,U_I
 \left(\sqrt{P_J/U_J}\,(1+\sqrt{U_J/U_I})\right)^3
 \ \le\ P_J^{3/2}\exp(2\delta w+o(w)).
\tag{6}
```

The outside first-group values affect the available tuples only through labels. One can specify those labels and the outside third-group bits with $`\exp(o(w))`$ choices. The common outside second-group bits cost $`U_I`$ choices, then use (1) for each of the three tuples. This proves (6).

If $`U_J<e^{-\delta w}U_I`$, each slice is contained in a union of constantly many translates of $`\prod_{i\in J} R_i`$ by assumption 2. Use zero on unused positions when interpreting $`R_i`$. Changing the other bits is an integer translation in each register. Count triples on this product instead, before translating and allowing boundedly many borrow patterns. Its triple count also satisfies the right side of (6). In this case the argument below is applied within one translate and borrow pattern at a time, to the actual points of the slice.

A triple as above lands in a common prefix in every active register with probability at most $`O_k(1)\prod_{i\in J}p_i^{-4a_i}`$ by independence of two difference vectors in each register. Here and below the $`p`$-digit reduction is taken before testing noncollinearity, with the bounded splitting of Masks §3. Thus the expected number of such triples sharing prefixes is bounded by

```math
        \exp(2\delta w+o(w))\prod_{i\in J}p_i^{3m-4a_i}.
```

Compared with the cube of the product in (3), the exponent savings in base $`p_i`$ are 0 at length 0, $`-6`$ at length 3, $`a_i-3-3/8`$ at intermediate lengths, and $`4r-3m`$ at the terminal length. Our choice of $`A`$ gives an exponential saving in $`w`$ even after (6). By Markov's inequality the actual triple count is at most the cube of the product in (3) times $`e^{-3\kappa w}`$ outside an exponentially small failure event, decreasing $`\kappa`$ if necessary. This argument counts triples **before** the trial tests, so no union bound over trials is needed.

Induct on $`|J|`$, starting with a completely fixed tuple. If a tested set of $`N`$ tuples has no coordinate line containing at least $`N/(4k)`$ of the tuples in its preimage, a positive proportion of its ordered triples are noncollinear in every active coordinate. Indeed the second point repeats the first in a given coordinate with probability at most $`1/(4k)`$, and otherwise the third is on their line with probability at most $`1/(4k)`$. The triple estimate proves the claim. If such a line exists, fix the coordinate on that line and use the induction hypothesis on the smaller slice. This costs at most $`p_i`$ values, or six in a terminal coordinate, by injectivity and the line bound. These costs fit in (3), uniformly since $`k`$ is bounded. If the designated coordinate itself was fixed in this step, its exponent is at least $`m-6`$ and even the cost $`p_i`$ leaves room for (4). When all nonfixed coordinates are terminal the line costs and all splitting factors are constant. This proves the lemma.

## 3. Applying the masks one register at a time

Keep a list of the requirements in §2 on unprocessed registers, and replace one of them by full mask membership. The trial and prefix bounds on that register, with the other requirements held fixed, are exactly the input bounds of Masks §4. Divide out the product in (3) for the other registers, including (4) whenever a designated register is still pending. Apply (1) of Masks and then the final independent-trial estimate with parameter $`u=s^2`$. This replaces the processed factor by $`s^{O(1)}`$. A bounded number of carry choices costs only a constant. Inductively, any fixed sequence of at most $`k`$ registers can be treated this way. At each step one may take a union bound over $`\exp(O(s))`$ simultaneous tests on the other registers, since each failure probability after the projection estimates is $`O(e^{-s^2})`$. Prefix values, offsets and the $`p_i^{m-r}`$ possible trial vectors at a given terminal prefix fit in this budget. The estimates with a **constant** coefficient in §2 are used before any register is processed.

In particular, on leaving one designated register unprocessed we get $`M\le s^{O(1)}(Z_*^{-1/2}+e^{-\kappa w})`$ at depth 3 and $`B\le s^{O(1)}`$ at subsequent depths in Masks §4. The trial mean there is at most $`s^{O(1)}(Z_*^{-1/2}+e^{-\kappa w}+p_*^{-1/8})`$. The saving depends on the number of fixed zero bits. It is exponential in $`w`$ when $`\log Z_*\gg w`$. For a shorter gap we retain the factor $`Z_*^{-1/2}`$ explicitly.
