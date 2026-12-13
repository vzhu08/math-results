# Adjacent stages

Vincent Zhu (research direction) and OpenAI Codex (construction and proof). 13 December 2026.

We prove (7) of the [main note](README.md). Let $`s=t^+`$, $`R=s-t`$, $`H=2^R`$, and use the later $`w,d`$. Corresponding parameters of the earlier stage are within fixed factors. All probability bounds are uniform in the target.

## Elementary properties of free masks

We will use the following properties on the side whose tables are inspected first. Write $`B`$ for its free register size.

1. At any given free value only $`O(1)`$ labels have a table containing it, before a common cyclic shift. Indeed, conditional on $`G`$, for each table the point has probability at most $`O(p^{3-m})`$ of membership. The first three shifts are common, each of the remaining planes allows at most three shifts, and there are boundedly many lifts. Independence across the $`\exp(o(w))`$ labels and a union bound over $`B`$ values give the claim with failure probability $`\exp(-\Omega(w))`$.
2. If this side is $`s`$, every mask meets each cyclic interval of length $`B/H`$ in $`O(\sqrt B/H)`$ points, also after any shift. This holds deterministically. Undo the cyclic shift and one choice of the boundedly many corrections in [Masks §2](MASKS.md). The raw words then lie in at most two intervals, allowing $`O(1+B/(Hp^{2m-1}))=O(p/H)`$ values of their most significant base-$`p`$ digit, since $`H=p^{o(1)}`$. That digit is a nonzero linear functional of the transformed coordinates. Take the last plane on which the functional is nonzero. Given the preceding prefix and the digit, the plane must lie on a specified line, allowing at most six choices. Each other plane admits at most $`3p`$ choices in order. Thus each prescribed digit allows at most $`6(3p)^{m-1}`$ words. Summing proves the bound.

## Setting up the comparison

Fix the correction choices in (5). A given target permits $`O(1)`$ choices of the high column $`h_s`$, since the earlier summand is $`O(2^s)`$. Consider one such choice and keep **all** $`h_t\in E_t`$.

Ordinary registers present in both stages are called common. On $`[0,t)`$ one of the two free registers consists of all positions outside the common ones. Call its stage active, breaking ties in favor of $`s`$. The other stage is passive. This uses §1 of the main note, and the top interval at $`s`$ contains $`[t,s)`$. Let $`B`$ now denote the size of the full active free register. Let $`V`$ be the product of the sizes of the noncommon ordinary registers on the passive side. There are at most two such registers.

Pass the carries through each run of common registers in the usual way. At the boundaries of the runs, the hole and the cut $`t`$, guess the incident carries. The number of choices is bounded by an absolute constant. The carries **inside** a common run are determined successively. At each common register, for each incoming carry, list the ordered pairs of labels and the outgoing carry for all representations of the target digit. Each list has bounded length. Its pairs do not repeat, and the carry is determined by the labels, by [Masks §§1–2](MASKS.md), since the stage types differ. Consequently there are at most $`C^d`$ possible pairs of common label vectors and each pair occurs at most once. We have used a fixed choice of boundary carries here and will sum over those choices at the end.

The active label vector consists just of the common labels. For a fixed active label, different possibilities on the common runs therefore use distinct passive common labels. No numerical information about the common positions is needed beyond these lists, as only the labels enter the free tables. Even counting all lists independently, their joint log cardinality is $`o(w)`$ by (3) of the main note, since each has bounded length. All noncommon bits together take $`O(w)`$ positions. The target bits there and the high part have $`\exp(O(w))`$ possibilities. Thus, after the passive masks and ordinary data are fixed, at most $`\exp(O(w))`$ separate tests on the active free tables suffice.

## Projected sets for a test

Condition on the ordinary masks, their labels, the passive tables and their shifts. We next describe the multiset of free values to test at each active label. We may overcount by omitting conditions. In a packed register, once carries at the cuts are fixed, the active value required before its cyclic shift is of the form

```math
                 v-y-z_{\mathrm{active},h}\pmod B ,
```

where $`v`$ is fixed by the target bits and carries and $`y`$ packs the other summand's bits in the same positions. This follows by adding the bit intervals, as in Masks §3. The high part $`h_t`$ is included in $`y`$ when $`s`$ is active. Equivalently, any fixed offsets in the high part can go in $`v`$. The two possibilities are as follows.

**If $`s`$ is active**, $`B=B_t V H`$. For one pair of common label vectors and one $`h_t`$, take as one set of $`y`$ all choices of the passive noncommon ordinary digits and then their compatible free values, inserting the low $`R`$ bits of $`h_t`$ above position $`t`$. This set has size $`O(\sqrt{V B_t})=O(\sqrt B/\sqrt H)`$. The offset from $`h_s`$ is fixed. For a given required value the inserted bits determine $`h_t`$ up to a bounded number of choices by (4). The passive noncommon ordinary values are then fixed. For each such choice the possible passive common labels have bounded multiplicity by property 1, because their full labels are distinct and the passive free value is fixed.

**If $`t`$ is active**, $`B H=B_s V`$. For each $`h_t`$, the high $`R`$ bits of the passive word are determined by the target and the carry at $`t`$. They occupy the top $`R`$ bits of its free register. Use one set for each common label pair and $`h_t`$ as before, now keeping only the specified high bits and projecting them away. Its size is at most

```math
                O(\sqrt V\,\sqrt{B_s}/H)=O(\sqrt B/\sqrt H)
```

by property 2. The projection is injective for a specified high string. Within this $`h_t`$ the multiplicity at a given active label and value is bounded as above by property 1.

We also need bounded multiplicity **across** $`h_t`$ in this second case. For each $`h_t`$ take the union of these projected sets over all passive common labels and all possible high strings. Its size is at most $`\sqrt B\exp(o(w))`$. The shifts $`z_{t,h_t}`$ translate these unions independently, conditional on the passive data. For any point the chance of being in at least $`l`$ translated unions is at most

```math
           \left(B^{-1/2}\exp(o(w))\right)^l
```

since $`|E_t|=\exp(o(w))`$. A sufficiently large fixed $`l`$ and a union bound over $`B`$ points suffice. This event does not depend on the target or on the active tables.

## The final upper tail

In either case fix the shifts as well. We have obtained multisets with bounded multiplicity per active label and value. Their total size over the active labels is at most

```math
            C^d |E_t|\sqrt B/\sqrt H\ll C^d\sqrt{R B}.
\tag{9}
```

The individual sets used above, with the active shifts absorbed in them before reflection, form a family of size $`\exp(o(w))`$ up to the common reflection $`v-y`$. Indeed they are indexed by common label pairs, columns, high strings and bounded carry choices, with the passive noncommon positions enumerated **within** each set. Include the union of the whole family as one more set. Its size is at most $`\sqrt B\exp(o(w))`$. None of these sets depends on the active $`G`$ or on its plane shifts.

Apply Masks §5 to this family. At depth 3 sum the prefix estimates over the individual sets of the test, with multiplicity. Their main terms give $`M=O(C^d\sqrt R)`$ in Masks §4 by (9), and their $`\exp(o(w))`$ errors give an exponentially small normalized total. At larger depths use the estimate for the union and bounded multiplicity per active label. The terminal trial bound is constant. The projection event just used works for **every** target by translation, even though the number of tests later on is larger. Carry patterns for the conversion to base $`p`$ can be treated separately throughout at bounded cost.

Finally the last independent trials in Masks §4 have total conditional mean $`O(C^d\sqrt R)=w^{1/8+o(1)}`$ or less. A threshold $`K w/\log w`$ has failure probability $`\le\exp(-c K w)`$ for some absolute $`c>0`$ and all sufficiently large $`w`$, by the bounded-variable tail there. Choose $`K`$ large enough for all $`\exp(O(w))`$ tests, including columns $`h_s`$. Earlier exposure failures cost $`O(e^{-s^2})`$ per test, apart from the shared projection and occupancy events of failure probability $`\exp(-\Omega(w))`$. The total is summable. Restoring the bounded number of correction and boundary choices proves (7).
