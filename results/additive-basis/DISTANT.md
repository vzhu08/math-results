# Distant stages

Vincent Zhu (research direction) and OpenAI Codex (construction and proof). 13 December 2026.

Use the [main construction](README.md), with $`t^+<s`$ and $`g=s-t^+`$. Here $`g\gg s^{1/4}`$. We prove (8). In this note $`d,w`$ refer to the later epoch. No compression of the set of targets is needed.

## 1. Sections of an old free mask

Consider the old free register of size $`U=B_t`$ with $`w_t\le w`$. Partition its bits into two parts of capacities $`U_J,U_I`$ consisting of boundedly many intervals, allowing empty parts. The number of intervals needed is an absolute constant specified by the partition in §2. For all sufficiently large $`t`$, outside events summable in $`t`$, these assertions hold simultaneously for all such cuts.

* For every label vector $`\lambda`$, old column $`h`$ and specified $`I`$-bits, the number of matching words in $`F_{t,\lambda}+z_{t,h}`$ is

```math
                  O(t^2)(1+\sqrt{U_J/U_I}).
```

* If $`U_J<e^{-\delta w_t}U_I`$, then for specified $`I`$-bits there are only $`O(1)`$ triples of a label vector, a column and a matching free word. Take $`\delta=D_0/m`$ as in the [projection lemma](PROJECTIONS.md), choosing $`D_0`$ large enough that $`3\log p_t\le\delta w_t/4`$ for the old free prime.

For the first assertion the points with the specified bits are translates of one set of size $`U_J`$. If this exceeds $`\sqrt U`$, fix enough of the varying bits to leave a shape of size between $`\sqrt U/2`$ and $`\sqrt U`$. These pieces are translates of a single shape. Apply [Masks §5](MASKS.md) at the old stage to all the shapes. The cuts have polynomially many choices, the number of labels is $`\exp(o(w_t))`$, and the number of offsets is $`O(U)`$. This proves the first assertion and gives a constant per label and column in the second, since there $`U_J/\sqrt U\le e^{-\delta w_t/2}`$.

For the second assertion also count the occupied labels and columns. For one column, conditional on the coordinate map and its cyclic shift, the chance of a hit for any particular label is at most

```math
              C U_J p_t^{3-m}\ll e^{-\delta w_t/4}.
```

This uses independence after three planes. Labels have independent tables. Conversely, conditional on the tables, different columns have independent cyclic shifts. The chance of any label hitting the section in one column is at most $`e^{o(w_t)}U_J/\sqrt U`$. In each argument a union bound over subsets of a sufficiently large fixed size gives a constant bound, simultaneously over the $`\exp(O(w_t))`$ possible prescribed bits, cuts and columns. Multiplying the two bounds proves the assertion. These probability estimates refer to the original law, so conditioning on the success of earlier tests is unnecessary. The stronger gap $`U_J<e^{-\delta w}U_I`$ in the projection lemma suffices since $`w\ge w_t`$.

## 2. Encoding the earlier words

Fix the corrections in (5) and the later column $`h_s`$, of which there are $`O(1)`$ possibilities at a fixed target. After subtracting fixed offsets (including $`4\cdot 2^t`$), the old summand to be paired with the later word is

```math
                       y=h2^t+x_t,\qquad h\in E_t .
```

Use $`R_t+4`$ bits for $`h`$, then pad by $`g-4`$ zeros to position $`s`$. Each current register gives one constraint by reflecting its part of $`y`$ in a prescribed target. This follows by guessing carries at register boundaries and packing the two possible pieces of the current free register as in [Masks §3](MASKS.md). The number of carry choices is at most $`C^d`$. The masks of the current ordinary registers also have boundedly many base-conversion cases each. Treat them separately. We can require actual membership and drop carry consistency only when taking upper bounds.

Every old ordinary interval lies wholly inside one current register. Use the following three groups of current registers.

1. On an unchanged ordinary interval, use the common coordinate map. The two actual values have $`O(1)`$ possibilities by the mixed sum bound in Masks §2, regardless of stage types. Fix these pairs, at total cost $`C^d`$.
2. Keep together the current free register $`*`$ and all current registers meeting old free bits or any of the $`R_t+4`$ bits of $`h`$. Call this collection $`J_0`$. Its cardinality is bounded by an absolute $`k`$. Indeed the old free positions consist of at most two intervals with total length at most $`5w_t`$, the high word has length $`o(w_t)`$, and each current ordinary register has length at least $`w/2`$. One may use $`k=30`$. These cuts of the old free positions require at most $`2k+4`$ intervals in §1.
3. The remaining ordinary registers are new and do not touch old free or column bits.

Every register in groups 2 and 3 has a coordinate map independent of the old stage, and these maps are mutually independent. Indeed an ordinary interval present since stage $`t`$ would be in group 1, as all changes are permanent. This is why the construction uses a free interval at a merger instead of temporarily removing a restriction and reinstating it.

In each register of group 3 the old ordinary positions support at most $`C^d\sqrt{P_i}`$ words, possibly with zero padding. Apply Masks §§4–5 to this set. Its size divided by $`\sqrt{P_i}`$ is $`s^{o(1)}`$, so (1) there and the bounded terminal mass give $`s^{O(1)}`$ possibilities at every offset. The exceptional probability is $`e^{-\Omega(w)}+O(\exp(O(s)-s^2))`$ per comparison. Fix the actual values in this group for the moment. The product cost is $`s^{O(d)}`$. We will save a factor when a final label is prescribed.

In $`J_0`$ use the four groups of bits of the [projection lemma](PROJECTIONS.md). The old ordinary words on each register, with their old labels, are the first group. Their size bound follows by multiplying the individual $`O(\sqrt P)`$ estimates and using $`C^d=s^{o(1)}`$. The old free word is the second group, with its sections controlled by §1. The old high word is the third group, with its slice bound from (4) of the main note, since the relevant positions have boundedly many components. The remaining bits are zero. In particular

```math
               \log Z_*\gg\min(g,w).
\tag{10}
```

This is because the top of the current free register contains at least $`w/2`$ bits. For supplying the input sets to the projection lemma the only relevant data from outside $`J_0`$ are old labels, of total log cardinality $`o(w)`$ by (3) of the main note. This remains true for $`w_t\ll w`$. No outside target information need be supplied to choose the projections. All numerical target values within the registers are offsets, treated simultaneously.

## 3. Counting the candidates before the last register

Apply the projection lemma on $`J_0`$ and expose the ordinary masks of $`J_0`$ one at a time as in its §3. Leave the free register unprocessed. Include both the estimates with and those without a saving. Sum over the at most $`s^{O(d)}`$ choices from groups 1 and 3. The resulting candidates are old words whose partners pass the current ordinary masks. For the required free value in the current table, including subtraction of the fixed shift $`z_{s,h_s}`$, we have the following simultaneous bounds. Write $`p`$ for the current free prime.

* The mass at a given prefix of length 3 is at most

```math
           s^{O(d)} e^{-c_0\min(g,w)} p^{m-6}
```

for some $`c_0>0`$, by (4) of the projection lemma and (10).
* For a specified prefix of length $`4\le a<r`$ the mass is at most $`s^{O(d)}p^{b(a)}`$.
* The number for one $`r`$-prefix passing any one specified suffix trial is at most $`s^{O(d)}`$. **If all current ordinary values are fixed**, the last number is $`O(1)`$. Indeed the old ordinary-register coordinates of $`y`$ are then fixed on the current ordinary positions by reflection. Apply the constant case of the projection lemma before exposing any ordinary register, with only $`*`$ nonfixed. Fixed register values in this argument are actual binary values. Splitting the free coordinate into the boundedly many injective pieces gives just a constant.

These statements count all labels together. For the last assertion one can simply retain exact ordinary membership and the actual values of the required partners. The finite-field test at the free register may still be an upper bound.

We next bound the last mass **per current label vector**. Fix a target, all external offsets, carry choices, a terminal prefix and trial, but sum over the ordinary values as above. Among the candidates, each new ordinary register sees at most $`s^{O(d)}`$ distinct actual values. By (2) of the main note the probability that some $`l`$ distinct such values have the same extra color is at most

```math
                 s^{O(dl)}\exp(-(l-1)w/d^2).
```

The sets of values tested here are independent of these colors. Old labels may use old colors, whereas membership in current ordinary masks uses none of the new colors. The number of tests is $`\exp(O(s))`$, including all targets, trial vectors and prefixes. Taking $`l=\lceil Kd^3\rceil`$ for a large absolute $`K`$ gives a summable failure bound. Group 1 already had only $`C^d`$ possible choices. Multiplying the bounds for the new ordinary registers and using the constant case for each fixed tuple proves a terminal trial bound of

```math
                             b_*\le d^{O(d)}
\tag{11}
```

per label. This argument uses only individual colors on the registers. It does not require that the entire vector of labels be a uniform independent hash.

## 4. Last exposure and summation

Now use the current free tables. The masks share their first three planes, so the first bound in §3 controls the normalized initial mass over **all** labels without any cost for their number. At subsequent depths use the second bound for each individual label and prefix. In [Masks (1)](MASKS.md) the resulting normalized mass at depth $`r`$ is

```math
     O\left(s^{O(d)}\big(e^{-c_0\min(g,w)}+s^2 p^{-1/8}\big)\right)
                         \le e^{-c_1\min(g,w)}
```

for some $`c_1>0`$, since $`d\log s=o(s^{1/4})`$. This also bounds the trial mean up to a constant. The final contributions are independent over the label and prefix pairs, with individual bound (11). Thus a threshold $`K' b_*s/\min(g,w)`$ suffices for an exponentially small failure probability in $`s`$ with arbitrarily large exponential rate, by the last tail in Masks §4. This pays for $`\exp(O(s))`$ simultaneous tests.

Restoring the $`C^d`$ carry choices and the boundedly many other offsets gives (8). The summable projection failures occurred before the large target union, uniformly over offsets. They cost $`\exp(-\Omega(w))`$ even after including all earlier choices of $`t`$, of which there are at most $`s`$. For the old section estimates of §1 count failures once at each old stage, as explained in the main note.
