# A smaller palette from unequal block radii

**Vincent Zhu (research direction) and OpenAI Codex (mathematical construction and writing)**

v2 · 13 December 2026 · Proposed sharpening of [the progression coloring](README.md)

**Comparison, 15 December 2026.** A [separate discussion](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) proposes a stronger exponent for the same fixed-span question. We have not verified it or established priority. [Scope and timeline](../../PRIOR-WORK.md#progression-colorings)

## Theorem

For every fixed integer $`H\ge3`$, one can color $`[1,N]`$ with at most

```math
 \exp\!\left(C_H(\log N)^{7/8}(\log\log N)^{5/8}\right)
 \tag{1}
```

colors for all sufficiently large $`N`$. Among terms of any nonconstant integer arithmetic progression at indices $`0,\ldots,H`$ that belong to $`[1,N]`$, at most one unordered pair of distinct terms has the same color. Thus (1) bounds $`h(N)`$ in [Erdős 160](https://www.erdosproblems.com/160). The order of growth remains open.

The earlier exponent $`9/10`$ came from first bounding the largest change and then allowing a period larger by another factor of about $`b`$. Here the period is chosen from the **mean** change. Each block gets a radius proportional to the square root of the distance of its score from a discontinuity. The product of these balls has a sufficiently small enlargement even though some radii are very small.

We use the digit argument of [Cinna Davis and GPT-6.2 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md), as recalled in [§1 of the earlier proof](README.md), and the [two-test selection lemma](SELECTION.md) refining their list method. All logs are natural unless a base is specified.

## 1. A partition for unequal radii

Write $`D=mb`$ and split $`\mathbb R^D`$ into $`m`$ blocks of dimension $`b`$. Given positive radii $`r_i`$ and $`h`$, assume

```math
                 b^2 h^2 \sum_{i=1}^m r_i^{-2}\le C m^2 .
 \tag{2}
```

Any set of at most $`\exp(m^3)`$ points can, for large $`m`$, be colored with $`\exp(O_C(m))`$ colors so that same-colored points $`x,y`$ satisfy

```math
   \|x-y\|\le h\quad\Longrightarrow\quad
       \|x_i-y_i\|\le 2r_i\quad\text{for all }i.
 \tag{3}
```

All norms are Euclidean.

Let $`K`$ be the product of the closed balls of radii $`r_i`$ centered at zero. Enlarge it to $`E=K+B_D(h)`$ by adding a closed Euclidean ball in the full dimension. We claim

```math
                      |E|/|K|\le \exp(O_C(m))
 \tag{4}
```

for Lebesgue volume. For $`z\in E`$ put $`t_i=(\|z_i\|-r_i)_+`$. Then $`\sum t_i^2\le h^2`$, so on the whole space the indicator of $`E`$ is bounded by $`e^m\prod_i\exp(-m t_i^2/h^2)`$. Divide the integral on each block by the volume of its ball. With $`\alpha_i=bh/(r_i\sqrt m)`$ the result is

```math
 1+\frac b{r_i}\int_0^\infty (1+t/r_i)^{b-1}e^{-m t^2/h^2}\,dt
 \le 1+\alpha_i\int_0^\infty e^{\alpha_i u-u^2}\,du
 \le 1+\sqrt\pi\,\alpha_i e^{\alpha_i^2/4}.
```

Its logarithm is $`O(1+\alpha_i^2)`$. As $`\sum\alpha_i^2\le Cm`$, multiplication proves (4).

Use the first-center argument of [the equal-radius lemma](SPREAD.md). In one trial take a sequence of independent uniform points in a cube containing all $`x+E`$. At $`x`$ use the first point in $`x+E`$. This point lies in $`x+K`$ with probability at least $`\exp(-C' m)`$ by (4), and in that case the trial is good at $`x`$. With $`\lceil\exp((C'+1)m)\rceil`$ independent trials, failure to get any good trial at a given point has probability at most $`\exp(-e^m)`$. A union bound allows every point to choose a good trial. Color by its index. For two points as in (3) the earlier of their first centers in the common trial also belongs to the other enlarged set. Thus the centers coincide, giving (3). Different families of points already distinguished by previous colors can use different radii and reuse the same trial indices.

## 2. Norms and shifts

Use the earlier digit color and all squared block norms with the new parameters

```math
 m=\lceil b^6(\log b)^5\rceil,\qquad D=mb,\qquad
 q=1+H!\lfloor 2^b/H!\rfloor,\qquad N_b=q^D .
```

The log of the palette size so far is $`O_H(D)`$ and $`N_b\le\exp(m^3)`$ for large $`b`$. In a collision the only remaining possibility is disjoint inner and outer pairs with common index sum. Denote their respective norm vectors by $`A,B`$, and write $`\Delta_i=B_i-A_i`$. From (3) in [the earlier proof](README.md), for the block distance $`a_i`$ within **either** pair we have

```math
           \Delta_i\ge0,\qquad a_i^2\le4H^2\Delta_i,\qquad
                          \Delta_i\le H^2 a_i^2 .
 \tag{5}
```

The integer increments have positive sum. Their mean $`\mu`$ lies in $`[1/m,bq^2]`$.

Use every dyadic real number $`\Lambda=2^j`$ with $`j\in\mathbb Z`$ and

```math
    b^2(\log m)/m\le \Lambda\le 2b^3 q^2\log m .
```

There are $`O(b)`$ choices. At a collision choose the one satisfying

```math
       b^2(\log m)\mu\le \Lambda<2b^2(\log m)\mu .
 \tag{6}
```

The following colors are imposed at every choice before considering any collision.

For a norm vector $`X`$ use shifts $`s=j/(8m)`$, $`0\le j<8m`$, and set

```math
                 d_i(s)=\operatorname{dist}(X_i/\Lambda-s,\mathbb Z).
```

Choose a shift $`s_X`$ with

```math
                 d_i(s_X)>0,\qquad \sum_i 1/d_i(s_X)\ll m\log m .
 \tag{7}
```

Indeed discard shifts within distance $`1/(16m)`$ of any of the $`m`$ points modulo one, removing at most $`2m`$ choices. For a fixed point the sum of reciprocal distances over the remaining shifts is $`O(m\log m)`$ by equal spacing and the harmonic sum. Average over shifts after summing over points. Break ties deterministically, for instance by minimizing the sum among remaining shifts and then taking the first minimizer.

Apply (3) within the class of each norm vector $`X`$, with

```math
       h^2=4H^2 m\Lambda/(b^2\log m),\qquad
       r_i^2=\Lambda d_i(s_X)/(16H^2).
```

Condition (2) follows from (7). Include these colors at log cost $`O_H(m)`$ per scale.

At (6), the squared distance in either equal-colored pair is at most $`4H^2m\mu\le h^2`$. Thus (3) and (5) imply, for $`X=A`$ and for $`X=B`$,

```math
            0\le\Delta_i/\Lambda\le d_i(s_X)/4 .
 \tag{8}
```

In particular the interval between $`A_i/\Lambda-s_X`$ and $`B_i/\Lambda-s_X`$ meets no integer. The two shifts may differ.

## 3. Detecting the change

Use the matrix of scores

```math
       F_s(X)_i=b^{-6}\lfloor b^6\{X_i/\Lambda-s\}\rfloor ,
       \qquad \delta=1/(4b^2\log m)
```

with fractional part in $`[0,1)`$. One row changes at most $`8mb^6`$ times per period, so including the designated shift there are at most $`\exp(O(m\log m))`$ different objects. The [selection lemma](SELECTION.md) gives sets $`T(X)`$ of size

```math
            O(b^2\log m\sqrt{m\log m})=O(m/(b\log b)).
```

At every such position include, for each digit $`z`$ in the block, the record

```math
              \lfloor b^4 z/\sqrt{\Lambda}\rfloor\bmod b^6 .
```

Identical norm vectors use identical positions. Pad to the common size bound. The log cost is $`O(m)`$ per scale.

For either designated shift the mean score increases from $`A`$ to $`B`$ by at least $`\mu/\Lambda-b^{-6}>\delta`$, by (6) and (8). Yet at a marked position of either pair the two endpoints of that pair are at block distance at most $`2H\sqrt{\Lambda}`$ by (5) and (8). Thus corresponding digit floors in the record differ by less than $`b^6`$ and must be equal. It follows that $`a_i^2\le b\Lambda/b^8`$ for this pair and $`\Delta_i/\Lambda\le H^2/b^7`$. For both designated shifts the score differences here are at most $`H^2/b^7+b^{-6}<\delta/8`$, by (8). This contradicts the selection lemma.

The total log palette size is $`O_H(D)`$. Since $`\log N_b\asymp b^8(\log b)^5`$ and $`\log N_{b+1}/\log N_b\to1`$, restriction from the next available size proves (1).

## 4. Density consequence and scope

In [the uniform-set statement](UNIFORM.md), under exactly the same hypotheses and with $`T=\log(1/\alpha)`$, the upper bound on the limit superior becomes

```math
               \exp\!\left(-c_{\mathcal A}\frac{T^{8/7}}{(\log T)^{5/7}}\right).
```

Indeed take $`M=\lfloor\exp(\eta T^{8/7}/(\log T)^{5/7})\rfloor`$ there. Equation (1) gives $`\log J\le O_{\mathcal A}(1)+O_{\mathcal A}(\eta^{7/8}T)`$ for $`0<\eta\le1`$ and sufficiently large $`T`$. Thus $`2W^2 J\alpha<1`$ for small enough fixed $`\eta`$ and the same written transfer applies.

This sharpening is a written proof. The previously checked Lean implication concerns the final list contradiction. It does not certify the geometric argument, the existence of the lists, the coloring theorem or the density consequence.
