# A stretched exponential upper bound for progression colorings

**Vincent Zhu (research direction) and OpenAI Codex (mathematical construction and writing)**

v3 · 13 December 2026 · Proposed proof for review

**Comparison, 15 December 2026.** A [separate discussion](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) proposes a stronger exponent for the same fixed-span question. We have not verified it or established priority. [Scope and timeline](../../PRIOR-WORK.md#progression-colorings)

[Uniform-set consequence](UNIFORM.md) · [Scope of the Lean proof and finite checks](VERIFICATION.md)

The [unequal-radius proof](ADAPTIVE.md) sharpens the log palette bound to $`O_H((\log N)^{7/8}(\log\log N)^{5/8})`$ and improves the density consequence. The first construction below supplies its digit argument.

The paper [Progression-free partitions](PARTITIONS.md) uses this bound to divide a cyclic group into nearly equal cells. Each cell avoids four-term progressions of nonzero step, with Fourier maximum at most the square root of its size times $`\exp(O(\sqrt{\log N\log\log N}))`$ off zero. The centered fourth Fourier moment has the leading term of an independent random set. The extension to longer patterns gives higher Gowers estimates over primes. These are written results, with a [Lean proof of one rank bound](VERIFICATION.md).

An independent AI review of the unequal-radius proof supported the bound and the substitution into the cited transfer. See the [first version](https://github.com/vzhu08/math-results/tree/73bd7c28417b3803f3b8db7ba9a2aaf309c4bd1e/results/progression-coloring) for the earlier estimate.

## First theorem

For every fixed $`H\ge3`$ and all sufficiently large $`N`$ there is a coloring of $`[1,N]`$ using at most

```math
           \exp\!\left(C_H (\log N)^{9/10}\sqrt{\log\log N}\right)
\tag{1}
```

colors with the following property. Of the terms of any integer progression $`u+jd`$, $`0\le j\le H`$, $`d\ne0`$, consider those lying in $`[1,N]`$. At most one unordered pair of distinct terms has equal colors.

In particular, $`H=3`$ gives the bound (1) for $`h(N)`$ in [Erdős 160](https://www.erdosproblems.com/160), the minimum number of colors forcing at least three different colors on every four-term progression. This does not determine its order of growth. The same estimate with a pattern-dependent constant forbids equal colors at all symmetric pairs in any fixed increasing integer pattern of even length at least four.

The starting point is the [December 12 result of Cinna Davis and GPT-6.2 Astra](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/), in particular [the coloring proof at revision febd5dbf0](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md). It obtains the same property with log palette size $`O_H(\log N/\log\log N)`$. We use its digit argument, block norms and the idea of orienting edges between lists. See also [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106) for the symmetric coloring question and [Shi and Dong](https://arxiv.org/abs/2607.20752) for earlier bounds and the digit boundary test.

The main difficulty in making the digit alphabet much larger is the number of possible block norms. We use [a Euclidean partition](SPREAD.md) to force enough total change at the scale of the largest block change. At each scale we compare periodic functions of the norms. Each word chooses its own shift to keep only a small number of blocks near the decreasing part of the function. A [selection lemma](SELECTION.md) lets the two words use different shifts. Its conclusion tolerates small errors, so the selected blocks require only a few bits per digit at that scale.

## 1. Parameters and the digit condition

Take a large integer $`b`$ and put

```math
 m=\lceil b^8(\log b)^5\rceil,\quad
 D=mb,\qquad q=1+H!\lfloor 2^b/H!\rfloor,\qquad N_b=q^D .
```

Translate the interval to $`[0,N_b)`$ and write each integer as $`D`$ base-$`q`$ digits, including leading zeros. Regard the digits as a vector $`x`$ in Euclidean space with $`m`$ blocks $`x_i`$ of $`b`$ digits each. Use natural logarithms unless a base is shown.

We include the bounded digit color of [Davis, §2](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md) at every position. We recall the argument to specify the needed property. Within an equal-color triple, or within each of two disjoint equal-color pairs on the progression, the digit vectors of the indicated terms have the form

```math
                              x(j)=w+jv
\tag{2}
```

with the same nonzero integer vector $`v`$.

Indeed, for a digit $`z`$ retain its residue modulo $`H!`$ and $`\lfloor 4Hz/q\rfloor`$. Also retain the integer parts of the logarithms to base $`1+1/H`$ of $`z+1`$ and $`q-z`$ modulo a fixed integer larger than $`2+\log_{1+1/H}(1+2H)`$. This distinguishes distances to the same boundary when the larger divided by the smaller is between $`1+1/H`$ and $`1+2H`$.

Consider the units digit. The first pair determines an integer slope $`a`$ for the digits by the residue condition. Since the distance of the indices is invertible modulo $`q`$, $`a`$ is congruent to the progression step modulo $`q`$. Every other equal-color pair also has digit slope congruent to this step, and the bin bound puts these slopes in $`(-q/(4H),q/(4H))`$. They coincide. For a triple this suffices.

For disjoint pairs, reflect all digits if needed so $`a\ge0`$. There can only be a wrap between the two pairs, with the first pair ending at index $`j`$ and the next one starting at $`k>j`$. In fact the whole lift has width below $`q`$, and no pair can straddle its jump. If a wrap occurs, $`a\ge1`$ and

```math
                   (q-z_j)+(z_k+1)=(k-j)a+1.
```

The larger distance on the left is between $`(k-j)a/2`$ and $`(k-j)a`$. Moving to the other member of its pair increases that distance by between $`a`$ and $`Ha`$, contradicting the logarithm test. The units digits are therefore affine on the indicated positions. Subtracting them and dividing by $`q`$ preserves integrality of the affine progression, since the difference of slopes is divisible by $`q`$ and then so is the difference of intercepts. Repetition proves (2).

Include all squared block norms $`A_i(x)=\|x_i\|^2`$ in the color, at total log cost $`O(mb)`$. A triple with equal colors is now impossible by strict convexity of the total squared norm along (2). For disjoint pairs, equality of total norms in each pair forces the two index sums to be equal. Call the pairs inner and outer, of index lengths $`p<r\le H`$. Write $`A`$ for the common norm vector of the inner pair and $`B`$ for that of the outer pair. With $`d_i=p\|v_i\|`$ the distance between inner endpoints in block $`i`$, we have

```math
              B_i-A_i=\frac{r^2-p^2}{4p^2}d_i^2 .
\tag{3}
```

This follows by averaging squared norms at opposite offsets from the common midpoint. It is the monotonicity used in the Davis construction.

## 2. Distances and scores

Use all dyadic $`R`$ with $`1\le R\le\sqrt b\,q`$. There are $`O(b)`$ of them. At each $`R`$ include the color of [the spread lemma](SPREAD.md) applied to the digit vectors. The total log cost is $`O(D)`$.

In an alleged collision of two pairs, choose the scale with

```math
                 R\le \max_i d_i <2R .
```

It exists since the vectors are integral and distinct. From the spread lemma and (3), for

```math
                  W=4H^2 R^2,\qquad c_H=1/(16H^4)
```

we have

```math
     0\le B_i-A_i\le W,\qquad
     \frac{1}{mW}\sum_i (B_i-A_i)\ge c_H/b^2 .
\tag{4}
```

All same-pair block distances are at most $`2HR`$ at this scale.

The remaining colors will be assigned at **every** scale without knowing the collision. Put $`P=\lceil b\log b\rceil`$. Let $`\phi`$ be periodic of period $`P`$, given on $`[0,P]`$ by

```math
 \phi(u)=
 \begin{cases}
      u/P & 0\le u\le P-1,\\
      (P-1)(P-u)/P & P-1\le u\le P .
 \end{cases}
```

It takes values in $`[0,1]`$ and is 1-Lipschitz. For any norm vector $`X`$ use the scores

```math
       F_s(X)_i=b^{-6}\left\lfloor b^6\phi(X_i/W-s)\right\rfloor,
       \qquad 0\le s<P,\quad s\text{ integral}.
\tag{5}
```

The mean of these $`m`$ scores is $`g_s(X)`$. There are at most $`\exp(O(m\log m))`$ distinct score matrices. In fact for each coordinate as $`X_i/W`$ traverses a period, each shifted score has $`O(b^6)`$ changes, so the full row has only $`O(Pb^6)`$ possibilities, counting breakpoint values separately.

Designate a shift $`s_X`$ minimizing the number of positions for which the argument $`X_i/W-s_X`$ modulo $`P`$ is within distance 1 of the descending segment $`[P-1,P]`$ on the circle. Break ties by the smallest shift. Mark all such positions. Each position qualifies at most four times over the shifts, hence at most $`4m/P`$ positions are marked. Retain the designated shift as part of the object in [the selection lemma](SELECTION.md). There are still only $`\exp(O(m\log m))`$ objects. Mark also its chosen positions $`T(X)`$ with

```math
                         \delta=\frac{c_H}{2Pb^2}.
```

Identical norm vectors get identical choices. The lemma bounds the total number of marks per word and scale by

```math
      4m/P+O_H(Pb^2\sqrt{m\log m})=O_H(m/(b\log b)).
\tag{6}
```


## 3. Recording the marked blocks

For each marked block record, for each digit $`z`$ in it, the value

```math
              \lfloor b^5 z/R\rfloor \pmod {b^7}.
\tag{7}
```

The indices can be recovered from the exact norm vector already in the color. List the blocks in order and pad to the uniform bound on length. This costs $`O(b\log b)`$ in log cardinality per block, hence $`O_H(m)`$ per scale and $`O_H(D)`$ overall by (6).

Return to the collision and its chosen scale. If $`i`$ is marked at $`A`$ or at $`B`$, the corresponding two endpoints have equal records (7). Their digit differences have magnitudes at most $`2HR`$, so the floors differ by less than $`b^7`$. Thus they are equal as integers. The block distance within this pair is at most $`\sqrt b\, R/b^5`$. Since the outer distance is larger than the inner one whenever there is a change, (3) gives

```math
                     (B_i-A_i)/W\le b^{-9}
\tag{8}
```

for **every** marked position of either norm vector.

Use $`s=s_A`$ or $`s=s_B`$. If a coordinate is unmarked at the object designating this shift, the entire interval from $`A_i/W-s`$ to $`B_i/W-s`$ lies on a rising segment, by (4). Hence the increase of $`\phi`$ is exactly $`(B_i-A_i)/(PW)`$. On the marked coordinates (8) and the Lipschitz bound give an error at most $`2b^{-9}`$ from this formula. Accounting for the floors in (5) and averaging gives

```math
       g_s(B)-g_s(A)
             \ge \frac{c_H}{Pb^2}-2b^{-9}-2b^{-6}
             \ge\delta
```

for both designated shifts, for large $`b`$. Yet at every position of $`T(A)\cup T(B)`$ the absolute score difference at any shift is at most $`b^{-9}+2b^{-6}<\delta/8`$, again by (8). This contradicts the selection lemma.

## 4. Size and scope

The total log palette size is $`O_H(D)`$ and $`\log N_b\asymp b^{10}(\log b)^5`$. Hence

```math
             D\asymp(\log N_b)^{9/10}\sqrt{\log\log N_b}.
```

The ratio $`\log N_{b+1}/\log N_b`$ tends to one. Restrict a coloring at the next available size to prove (1) for all sufficiently large $`N`$.

This is a written upper bound. It does not give a matching lower bound. In particular, improving it all the way to the scale $`\exp(O(\sqrt{\log N}))`$ would require further ideas.
