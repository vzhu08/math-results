# Constructing the monotone embedding

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · v1 · 13 December 2026

We prove sufficiency in [the capacity assertion](README.md). We use the [prefix weights](PREFIX.md) and the [rounding lemma](ROUNDING.md). The argument below is for binary trees.

## 1. Setup

Assume $`n\to\infty`$, $`d/n\to p`$ and the ratio of $`2^d`$ to the appropriate volume is at most $`\tau-\epsilon`$, for fixed $`0<\epsilon<\tau`$. In the case of one-element extensions set $`J=0`$. Otherwise take $`J`$ sufficiently large but fixed. With $`0<\gamma<\epsilon/5`$ fixed we can arrange that

```math
       D_*=\sum_{j=d}^{d+J}\binom nj,\qquad
       F_*=\frac{2^d}{D_*}\le \tau-3\gamma .
 \tag{13}
```

Indeed a geometric tail bounds the volume omitted. Write

```math
                  F_j=2^j/\binom nj,\qquad
                  \pi_j=\binom nj/D_* \quad(d\le j\le d+J).
```

In either case $`F_d\le \tau K+o(1)`$ since $`V(n,d)/\binom nd\to K`$. Hence $`F_{d-1}<0.25`$ for large $`n`$ by $`F_{j-1}/F_j=(n-j+1)/(2j)`$. Choose $`\gamma`$ small enough that $`F_{d-1}<\tau-3\gamma`$ too.

Use the first $`k`$ levels from the prefix construction with this $`\gamma`$. For every depth $`i`$ through $`d-1`$ let $`\mathcal C_i`$ denote the distinct $`i`$-sets assigned to the vertices at that depth. Initially we have these through $`k`$. At an ordinary step, from $`i`$ to $`i+1<d`$, give each $`S\in\mathcal C_i`$ tentative weight

```math
         L(S,T)=\frac{2}{n-i}\frac{h(T)}{h(S)}
 \tag{14}
```

on each $`(i+1)`$-superset $`T`$. At the last step, from $`i=d-1`$, use instead

```math
             L(S,T)=\frac{2\pi_j}{\binom{n-d+1}{j-d+1}}
                          \frac{h(T)}{h(S)}
        \quad(S\subset T,\ |T|=j,\ d\le j\le d+J).
 \tag{15}
```

Unspecified entries are zero. Row sums are two for (14) and $`2+o(1)`$ uniformly for (15) by (8). Our estimates must hold at the same time for all allowed target sizes.

A target is **overloaded** when its column sum exceeds $`1-\eta`$. Fix $`\eta>0`$ small enough that

```math
              (\tau-3\gamma)/(\tau-\gamma)<1-5\eta .
```

Put $`j_0=d-\lceil(\log n)^2\rceil`$ and $`t=\lceil\sqrt n\rceil`$. We will maintain the following requirements on the matrix at the next step.

* No target of size $`j<j_0`$ or $`j>d`$ is overloaded.
* When $`j_0\le j\le d`$, each $`(j-1)`$-set has fewer than $`t`$ overloaded immediate supersets. This is required even of sets outside the tree.

If the requirements hold, delete overloaded columns and normalize each row to sum to two. Each deleted entry had size $`O(1/n)`$ by (7). For ordinary steps the inflation factor is at most

```math
 c_i=\begin{cases}
       1 & i+1<j_0,\\
       1+C_0/\sqrt n & i+1\ge j_0
     \end{cases}
```

for a sufficiently large constant $`C_0`$. For (15) this factor is at most $`1+o(1)`$ by (8). Thus every column sum after normalization is at most one. The rounding lemma selects two distinct children for each parent and never repeats a target. Assign those children to the two next letters in any order. Earlier levels have smaller set sizes, so the injection is preserved.

It remains to show the requirements can be maintained. The case $`j\le0.3n`$ holds deterministically for (14) since the load is at most $`(1+o(1))\,2j/(n-j+1)`$ by (7). This includes the first step following depth $`k`$.

## 2. Control before the last rounding for a target

For every $`T`$ of size $`0.3n<j\le d+J`$ put

```math
       e=\min(j,d)-2,\qquad r=j-e,\qquad
       Y_i(T)=\sum_{S\in\mathcal C_i,\, S\subseteq T}\frac{h(T)}{h(S)} .
```

Here $`2\le r\le J+2`$. To bound the load of $`T`$ we will need concentration through level $`e`$ and then a separate estimate in the rounding to level $`e+1`$. Define

```math
   \mu_i(j)=\frac{2^i\binom ji}{\binom ni}
           =\frac{F_j}{2^{j-i}}\binom{n-i}{j-i},\qquad
   a_i(j)=\frac{\mu_{i+1}(j)}{\mu_i(j)}=\frac{2(j-i)}{n-i}.
```

Below, conditional expectations are for the next rounding with the current tree fixed, after deletion and normalization. For all ordinary steps with $`k\le i\le e`$,

```math
            \mathbb E[Y_{i+1}(T)\mid\mathcal C_i]
                              \le c_i a_i(j)Y_i(T).
 \tag{16}
```

Every parent inside $`T`$ has $`j-i`$ possible next sets inside $`T`$. Multiplying (14) by the child's weight cancels its $`h`$ factor. Deletion only reduces this sum before normalization.

Let $`B_l(T)`$ be the maximum of $`h(T)/h(S)`$ over all $`l`$-subsets of $`T`$. At each step impose for all $`T`$ with $`i<e`$,

```math
       \sqrt{Y_{i+1}(T)}
         \le\sqrt{c_i a_i(j)Y_i(T)}+3\sqrt{n B_{i+1}(T)} .
 \tag{17}
```

This costs failure probability at most $`2^n e^{-9n}`$ per step by (12). We next deduce, uniformly whenever these inequalities hold through $`e`$,

```math
 Y_e(T)\le
 \begin{cases}
    o(n^r) & j<j_0,\\
    \mu_e(j)/(\tau-\gamma)+o(n^r) & j\ge j_0 .
 \end{cases}
 \tag{18}
```


Indeed $`\prod_{i=k}^{d-2}c_i=1+o(1)`$, so iteration of (17) gives

```math
 \sqrt{Y_e(T)}
 \le (1+o(1))\left(
    \sqrt{Y_k(T)P_k}+3\sum_{l=k+1}^{e}\sqrt{n B_l(T)P_l}
                  \right),
 \qquad P_l=\mu_e(j)/\mu_l(j).
 \tag{19}
```

By (5) and (6), $`Y_k(T)\le M/(\tau-\gamma)`$. For $`j\ge j_0`$ we have $`\mu_k(j)=(1+o(1))M`$ by the product formula for the binomial ratio, since $`k=O(\log n)`$ and $`|j-d|=O((\log n)^2)`$. Also $`F_j=O(1)`$ in this range by (13) and successive ratios, so $`\mu_e(j)=O(n^r)`$. For $`0.3n<j<j_0`$, $`F_j`$ is smaller than every inverse polynomial uniformly. To see this, $`F_j`$ is log-convex in $`j`$. At the lower endpoint Stirling gives exponential decay, while moving from $`d`$ back $`\lceil(\log n)^2\rceil`$ steps the ratio is bounded away from one on the small side. For $`l=O(\log n)`$ in this range $`\mu_l(j)`$ is at least an inverse polynomial. This proves the needed estimates for the first term in (19).

Here is a bound of $`o(n^{r/2})`$ for the sum.

1. For $`k<l\le l_0=k+\lceil20\log n\rceil`$, the range bound from the prefix argument gives $`B_l(T)=O(\log n)`$. For $`j<j_0`$ each $`P_l`$ here is smaller than every inverse polynomial. For $`j\ge j_0`$ we have $`\mu_l(j)\ge \mu_k(j)(1.5)^{l-k}`$ as $`2p>1.5`$. The sum here is $`O(n^{r/2}\sqrt{n\log n/M})=o(n^{r/2})`$ by (3).
2. For $`l_0\le l\le e-3`$ we have $`P_l=O(n^{r-5})`$. In fact $`P_{l_0}`$ satisfies this by the preceding estimates and $`20\log(1.5)>5`$. At the other endpoint $`P_{e-3}=O(n^{-3})`$ from the last three factors $`a_i(j)`$. Between them $`P_l`$ is log-convex since $`a_i(j)`$ decreases with $`i`$. Now $`B_l(T)=O(n^{0.70})`$, so even $`n`$ terms cost $`O(n\, n^{(1.70+r-5)/2})=o(n^{r/2})`$.
3. For $`e-2\le l\le e`$, $`P_l=O(1)`$ and (7) gives $`B_l(T)\le 1+o(1)`$. These terms cost $`O(\sqrt n)`$.

This proves (18).

## 3. Controlling the overloaded targets

Consider a rounding from depth $`e`$ to $`e+1`$ and every $`T`$ for which this is the last rounding before its column is tested. The pertinent column sum will be

```math
       \lambda(T)=b_jY_{e+1}(T),\qquad
       b_j=
       \begin{cases}
       2/(n-j+1) & j<d,\\
       2\pi_j/\binom{n-d+1}{j-d+1} & d\le j\le d+J .
       \end{cases}
```

For these $`j`$, $`b_j=O(n^{-(r-1)})`$. It follows from (16) and (18), using $`a_e(j)=O(1/n)`$, that

```math
                 \mathbb E[\lambda(T)\mid\mathcal C_e]\le
      \begin{cases}
         o(1) & j<j_0,\\
         1-4\eta & j\ge j_0 .
      \end{cases}
 \tag{20}
```

Indeed $`b_j\mu_{e+1}(j)`$ equals $`F_j`$ for $`j<d`$ and $`F_*`$ for $`j\ge d`$. For $`j_0\le j<d`$, $`F_j\le F_{d-1}`$, and (13) handles the last step. This calculation is for the tentative weights for the **next** step.

As a function of the target indicators in the present rounding, $`\lambda(T)`$ is a nonnegative weighted sum with maximum weight $`O(n^{-(r-1)})`$ by (7).

* When $`0.3n<j<j_0`$, (11) at $`1-\eta`$ gives probability $`\exp(-\omega(n))`$ of overload, since the mean tends uniformly to zero and $`r=2`$. For $`j>d`$ the fixed gap in (20) gives $`\exp(-\Omega(n^2))`$ since $`r\ge3`$. A union bound over at most $`2^n`$ sets suffices.
* When $`j_0\le j\le d`$, fix any $`(j-1)`$-set $`S`$ and $`t`$ different $`j`$-supersets $`T_1,\ldots,T_t`$ of it. In each $`\lambda(T_i)`$ omit the indicator of $`S`$. This drops at most $`O(1/n)`$ from each sum. **No other indicator occurs in two sums**, since two different targets in this list have intersection exactly $`S`$. Thus the total of the reduced loads has maximum weight $`O(1/n)`$ and conditional mean at most $`(1-4\eta)t`$. If all the targets are overloaded, the total exceeds $`(1-2\eta)t`$ for large $`n`$. By (11) this costs $`\exp(-\Omega(nt))`$. Even the bound $`2^n n^t`$ on the number of choices is sufficient.

Consequently at every rounding through depth $`d-1`$ we can simultaneously satisfy (17) for the targets that still need it and the next matrix requirements for the others. More explicitly, start from the deterministic prefix, construct the current feasible matrix and round it. Conditional on any previously successful choices the union of the failure probabilities just estimated and the one for (17) is less than one. Choose a successful outcome and continue. This inductive argument relies only on the current conditional distribution. The final matrix (15) now has the required properties, so its deletion, normalization and rounding finish the embedding.

All selected edges increase by one element except possibly those from depth $`d-1`$ to the leaves. When $`J=0`$ they too increase by one. This proves both sufficiency statements.
