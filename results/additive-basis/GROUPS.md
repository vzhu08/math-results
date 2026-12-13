# A squared iterated logarithm in the denominator

**Vincent Zhu (research direction) and OpenAI Codex (construction and writing)**

13 December 2026 · Proposed strengthening of the [pointwise bound](README.md)

**Novelty.** We believe the squared log-log denominator with eventual coverage is new. [Comparison with prior work, 13 December 2026](../../PRIOR-WORK.md#additive-bases)

## Statement

There is a set $`A`$ of positive integers with

```math
             1\le r_A(n)\ll \frac{\log n}{(\log\log n)^2}
```

for **every** sufficiently large $`n`$, counting ordered pairs with the diagonal counted once. The upper bound still diverges. This is a partial result toward [Erdős #28](https://www.erdosproblems.com/28). We use the ingredients and attributions in the [main note](README.md), including the stated progression coloring theorem.

Here are the changes to the proof. In the basic construction the terminal trial estimate in [Distant stages](DISTANT.md) costs a power of $`d`$ for every ordinary register. By using one color on several registers we pay just $`\exp(O(d))`$ in total. Grouping arbitrarily would introduce a dependence on earlier digits outside a slice. The location of the earlier free positions indicates where to separate the groups.

## 1. Choice of groups

Now take $`d_j`$ to be the largest power of two at most $`\gamma j`$. Keep $`w,R`$, the partition algorithm and high columns of the main note with this new $`d_j`$. Thus $`w\asymp s/\log s`$. The constant $`\gamma`$ is small and positive.

At a stage $`t`$ let $`T_t`$ consist of its free positions and the positions $`[t,t+R_t+4)`$ occupied by its high word. We partition the list of ordinary registers at $`t`$ into groups, each containing at most $`\lceil\log d_t\rceil`$ registers. Impose two requirements.

* A register which is not common to $`t`$ and its immediate predecessor, or not common to $`t`$ and its immediate successor, is a singleton. This costs $`O(1)`$ cuts. Ignore the predecessor at the first stage.
* For every later stage $`s`$, and every register there **meeting** $`T_t`$, the ordinary registers of $`t`$ inside it must be a union of whole groups. Recall that old ordinary intervals are never split.

To see that the second rule is inexpensive, fix $`t`$. All future ordinary intervals and holes are dyadic intervals, aligned at multiples of their length. Their lengths are at least $`w_t/2`$. At each length only a bounded number can meet $`T_t`$, a union of at most two intervals of total length $`O(w_t)`$. There are $`O(1+\log d_t)`$ relevant lengths up to $`2t`$. Longer dyadic intervals cannot make an interior cut on $`[0,t)`$. For a future free register we must also account for its top interval. If the top starts before $`t+R_t+4`$, then $`s-t\le 4w_s+R_t+4`$. For large $`t`$ this implies $`s<2t`$, $`w_s\le2w_t`$ and $`s-t=O(w_t)`$. Only boundedly many steps occur in this range. Hence there are only boundedly many top starts and corresponding hole positions. Otherwise the top does not cut the old word, and a hole in a free register meeting $`T_t`$ must itself meet $`T_t`$. These observations allow the required separations by $`O(1+\log d_t)`$ cuts. The cuts can be made between old registers because of coarsening. Subdivide the resulting lists to meet the length limit. There are $`O(d_t/\log d_t)`$ groups, all chosen independently of the random data.

## 2. Labels and probability margins

Keep the individual labels of [Masks §2](MASKS.md), omitting the extra colors (2) of the main note. Instead, to the ordered tuple of actual ordinary values in each group assign a fresh independent uniform color from

```math
                       \left\lceil\exp(w/d^K)\right\rceil
\tag{12}
```

possibilities, where $`w,d`$ belong to the stage assigning the color. Here $`K`$ is a sufficiently large **fixed** integer. Include one such color per group in the index of its free table. Color choices at different tuples, groups and stages are independent.

For clarity, the following use of small constants is common to both stage comparisons. We can replace the $`o(w)`$ bound on the log of the number of labels in the main proof by $`\rho w`$ for a sufficiently small fixed $`\rho>0`$. Choose the geometric bounds on lengths, then $`D_0,A,\epsilon,m`$ of [Projections](PROJECTIONS.md), then $`K`$, then $`\rho`$, and finally $`\gamma`$. Indeed the new log bound is

```math
             O_m(d w/\log w)+O(d w/d^K)
                   \le O_m(\gamma) w+o(w).
```

The following checks detail where the replacement matters.

* In Masks §5 the variance and triple tests have an exponential margin $`\exp(-c_m w)`$, using the strict gap $`a-3-3/8>0`$ in the latter. In a union of $`\exp(O(\rho w)+o(w))`$ sets the factor enters with at most a fixed power, including the cubic count on their union. One can retain half the margin. The normalized depth-three errors summed over this many sets still decay exponentially. In Adjacent stages the one-point and shifted-union occupancy tests have an exponential margin from $`p^{3-m}`$ and $`B^{-1/2}`$ respectively. In Distant stages §1 use $`\rho<\delta/16`$ for the small-section column test. The label test on a fixed column also retains an exponential margin. These bounds have absolute fixed multiplicities after increasing the constants in their union bounds.
* In Projections the uniformity costs an additional $`\exp(O(\rho w))`$ in the number of input sets, of small slices or pieces in (5), and in the triple count (6). The small-case error has an exponential margin by the choice of $`\epsilon`$. The large-case inequality for $`A`$ leaves a strict margin in the exponent divided by $`w`$. Choose $`\rho`$ small enough for both. The number of registers in that lemma remains bounded, and the inputs are indexed by whole vectors of labels, so none of these losses is raised to a growing power. The third-group word still has only $`\exp(o(w))`$ choices.
* The conditional estimates with $`\exp(O(s))`$ or $`\exp(O(w))`$ tests need no new saving. The bounds $`C^d`$ for sizes and counts now satisfy $`C^d\le s^{O_m(\gamma)}`$ in place of $`s^{o(1)}`$. These fit into all polynomial bounds. In particular the trial mean in Adjacent stages is at most $`w^{1/8+O_m(\gamma)+o(1)}\le w^{1/3}`$ after reducing $`\gamma`$. Its final tail still has the required exponential rate in $`w`$.

## 3. Adjacent stages

At a common register, for fixed numerical target and incoming carry, one ordered pair of individual labels determines the two actual values. This continues to hold without (12). The individual lists determine all the common label pairs and the carries as before. For each side additionally record, for each group of common registers, its color for every possible choice from those individual lists, allowing both incoming carries. These records may include inconsistent choices, which are simply ignored. If $`C_2`$ bounds the combined length of the two lists at any one register, the number of entries for a group is at most $`C_2^{\lceil\log d\rceil}`$. Thus the total extra log cost on that side is

```math
                O\big(d\,C_2^{\lceil\log d\rceil}(1+w/d^K)\big)=o(w)
```

by choice of $`K`$. All noncommon registers are singletons so their colors can be read from their actual values when forming the passive sets. In particular those sets, up to the common reflection, still depend only on labels, columns and high strings. The log count of tests is $`O(w)`$. The ordered label pair remains unique, so the multiplicities and all the estimates in [Adjacent stages](ADJACENT.md) apply. This yields $`O(w/\log w)`$.

## 4. Distant stages

Use the earlier set and positions of [Distant stages §2](DISTANT.md). When the current free register meets $`T_t`$, use precisely the same collection $`J_0`$. Every one of its registers meets $`T_t`$. Consequently, in the first group of bits of each input register of Projections we may label the old ordinary values by **all** their individual labels and all group colors assigned to them. By §1 each group there is complete. The remaining old labels and colors are outside parameters. Hence for a slice the set of old free words depends on the fixed outside ordinary values only through labels. All the arguments in Projections apply to this labeling, including the decomposition into products in the small-$`U_J`$ case.

There is a separate case when the current free register $`*`$ misses $`T_t`$. Its top then lies wholly above the old high word. Apply the simultaneous projection lemma **without** $`*`$ to the registers that meet $`T_t`$. For each fixed old value on $`*`$ and fixed remaining outside data we have a polynomial bound from that lemma and its sequential exposure, uniformly in the outside labels. If the collection is empty use the trivial bound 1. As before, ordinary registers outside the collection cost at most $`s^{O(d)}`$ in total. This statement is uniform over the old values on $`*`$, since the outside labels together have log count at most $`\rho w`$ for large stages.

On $`*`$ alone the earlier values are contained in a fixed product of old ordinary supports and zero positions. Its size is at most $`C^d\sqrt{P_*/Z_*}`$, where $`\log Z_*\gg w`$. Apply Masks §5 to this one product. The depth-three mass has the required exponential saving, the larger prefix estimates hold, and each terminal trial has a constant bound on the number of possible register values. Multiply the first two bounds and the raw trial bound by $`s^{O(d)}`$ to count all the possibilities on the other registers. If the current ordinary values are fixed, at most a constant number of full tuples remains in the trial, since each old value on $`*`$ now determines the whole old word. This proves all the inputs to Distant stages §3 even if a group crosses between the old ordinary values in $`*`$ and the other outside data.

Finally redo the last color step in that section. Before (12) each raw terminal list of at most $`s^{O(d)}`$ candidates is independent of the current group colors. Even when some of the coordinate maps are unchanged, colors are assigned afresh. Among the candidate tuples for any **one group**, the probability that some $`l`$ distinct tuples share a color is at most

```math
              s^{O(dl)}\exp(-(l-1)w/d^K).
```

Use $`l=\lceil K' d^{K+1}\rceil`$ with $`K'`$ large enough for all $`\exp(O(s))`$ tests. The failure probabilities remain summable. Thus for a prescribed vector of labels and group colors the number of possible tuples of ordinary values is at most

```math
                  l^{O(d/\log d)}=\exp(O(d)).
```

The constant bound upon fixing those values gives (11) of Distant stages with $`\exp(O(d))`$ instead of $`d^{O(d)}`$. Restoring carries and the other bounded choices costs only $`\exp(O(d))`$ as well.

## 5. Conclusion

The same-stage estimate is $`C^d R`$. The sum over the distant stages is at most $`\exp(O(d))s^{3/4}\log s`$. All constants in these exponents are independent of the final choice of $`\gamma`$. For small enough $`\gamma`$ both are $`O(s^{9/10})`$. The adjacent bound is $`O(w/\log w)=O(s/(\log s)^2)`$. The summability, coverage and final conversion to $`n`$ are unchanged. This proves the stated bound under the cited coloring input. No part of this strengthening has been formalized beyond the [mixed-plane implication](VERIFICATION.md) used in both versions.

A further independent AI review supported both written bounds conditional on the coloring input. A particularly useful check for a reader is the counting of distinct pieces in the small-$`U_J`$ case of [Projections §2](PROJECTIONS.md). The [finite checker](check.py) also tests the grouping on 490,545 ordered pairs of nonadjacent stages in the reduced schedule. It found at most 11 interior cuts before enforcing the group size limit. This number is specific to the test.
