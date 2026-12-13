# Which sums of adjacent products occur with a prescribed last entry?

**Vincent Zhu** (research direction) and **OpenAI Codex** (construction, proof and code)

13 December 2026 · Version 1

Given a permutation of $`1,\ldots,n`$ ending in $`j`$, add the products of its consecutive terms. We determine every possible sum for each $`j`$. Without an endpoint constraint there are no gaps for $`n\ge6`$. With the final entry fixed there are at most four gaps for $`n\ge9`$.

For $`j=n`$ this gives an arithmetic criterion for [Sun's Conjecture 4.8(ii)](https://link.springer.com/content/pdf/10.1007/s10801-021-01028-8.pdf#page=17). The conjecture holds for all sufficiently large $`n`$ and throughout $`5\le n\le 2^{1000000}`$. The [power-of-two argument](POWERS.md) leaves a possible finite exceptional set beyond the checked range.

## The spectrum

Write $`A=(n^3-n)/6`$, $`\epsilon=n\bmod 2`$, $`h=\lceil n/2\rceil`$, $`D=n-j`$. Set

```math
v=\max\{j-\epsilon,\,2n+\epsilon-3j\},\qquad
L=A+\frac{D^2+v}{2},\qquad U=2A+\frac{D(n+j-3)}2.
```


**Theorem.** For $`n\ge9`$ and $`1\le j\le n`$, take all integers from $`L`$ through $`U`$, then make just the following deletions.

* If $`j=h`$, delete $`L+1`$.
* Delete $`U-d`$ for the offsets $`d`$ in the table.

| $`D`$ | Offsets |
|---:|:---|
| 0 | 1, 2, 4, 5 |
| 1 | 1, 2, 5 |
| 2 or 3 | 2 |
| at least 4 | none |

For example, at $`n=9`$ ending in 5 gives $`130`$ through $`262`$ except $`131`$. Ending in 9 gives $`124`$ through $`240`$ except $`235,236,238,239`$.

### Two bounds

Prepend 0, which leaves the score $`F`$ unchanged. This gives a path from 0 to $`j`$ through every vertex of $`[0,n]`$ exactly once. Over directed edges $`(a,b)`$ put $`d=b-a`$, $`c=a+b`$. Expanding squares and counting interior vertices twice gives

```math
V=\sum(c-n)^2=2F-2A-D^2,\qquad
E=\sum d^2=2\sum_{i=1}^n i^2-j^2-2F.
```


Since $`\sum|d|\ge 2n-j`$ by way of $`n`$ and $`d^2\ge3|d|-2`$, we have $`E\ge4n-3j`$. This is $`F\le U`$.

For $`t=n,n+1`$ fold the interval with $`f_t(x)=\min(x,t-x)`$. Reflection preserves $`f_t`$, so

```math
|f_t(a)-f_t(b)|=|f_t(a)-f_t(t-b)|\le |a+b-t|\le(a+b-t)^2 .
```


The path visits $`\lfloor t/2\rfloor`$, so the sum on the right is at least $`2\lfloor t/2\rfloor-f_t(j)`$. Taking $`t=n`$ and using $`f_n(j)\le n-j`$ yields $`V\ge j-\epsilon`$. Since $`\sum(c-n)=D`$, taking $`t=n+1`$ and using $`f_{n+1}(j)\le j`$ yields $`V+n-2D\ge n+\epsilon-j`$. This proves $`F\ge L`$.

### The gap just above the minimum

When $`j=h`$ we have $`v=D`$. A score of $`L+1`$ would give $`\sum(c-n)(c-n-1)=2`$. Exactly one edge would have sum outside $`\{n,n+1\}`$. Yet the edges with those two sums form precisely the undirected path $`0,n,1,n-1,2,n-2,\ldots,h`$. Replacing a single edge while keeping both endpoints and hence every vertex degree is impossible. The replacement would have to join the very same two vertices.

### The gaps just below the maximum

Use induction starting at $`n=9,10`$. Suppose $`q=U-F`$ is in the row indexed by $`D`$ in the table. Let $`R`$ be the total length of negative steps. Then $`\sum |d|=j+2R`$ and $`R\ge D`$. Consequently

```math
q=\frac{E-(4n-3j)}2
=3(R-D)+\sum\frac{(|d|-1)(|d|-2)}2 .
```


The total length of the steps of length at least two is at most

```math
2\sum(|d|-1)=2(2R-D)\le 2D+4\lfloor q/3\rfloor\le 6
```


by the table. For $`n\ge11`$ there are $`j\ge8`$ unit cuts between 0 and $`j`$. Some cut is crossed only by the unit edge at that cut, and the path must cross it exactly once. Contract the edge, reducing all labels above the cut by one. Every other length is unchanged. Now $`n,j`$ both drop by one, $`D`$ stays fixed and $`E`$ drops by one. This preserves $`q`$, contradicting the preceding order.

### Filling the rest

Use the same induction bases. Write $`W(n,j)=U-L`$ and use subscripts to specify the parameters of $`L,U,V,E,v`$. Two smaller spectra are translated into the desired one. The following maps act on paths that already include the initial 0.

* **Upper end, $`j\ge2`$.** Increase all labels of an $`(n-1,j-1)`$ path by one and prepend 0. This adds one to $`E`$ and preserves $`U-F`$.
* **Upper end, $`j=1`$.** Reverse an $`(n-1,1)`$ path, increase its labels by one and prepend 0. This adds four to $`E`$, again preserving $`U-F`$.
* **Lower end, $`j<n`$.** On an $`(n-1,n-j)`$ path replace $`x`$ by $`n-x`$ and prepend 0. This changes $`V`$ by $`n+1-2j`$, since the first edge contributes zero and the remaining sum is the old sum of $`(c-n)^2`$ with center moved from $`n-1`$ to $`n`$. Substitution gives $`v_{n,j}-v_{n-1,n-j}=n+1-2j`$, preserving $`F-L`$.
* **Lower end, $`j=n`$.** Increase the labels of an $`(n-2,n-2)`$ path by one, reverse it, prepend 0 and append $`n`$. The new outside edge sums are $`n-1,n+1`$. Thus $`V`$ and $`v`$ both increase by two, preserving $`F-L`$.

In the upper copy the offsets from the top are unchanged, including the applicable row of the table (for $`j=1`$ both rows are empty). In the lower copy the deletion at distance one from the bottom occurs exactly when $`j=h`$, since $`n-h=\lceil(n-1)/2\rceil`$ and the two largest-endpoint paths in the last rule have no such deletion.

Let $`W_l,W_u`$ denote the widths of the lower and upper copies. The lower copy works up to $`L+W_l-6`$ subject only to its bottom deletion. The upper copy works down to $`U-W_u+2`$ subject only to its top deletions. It suffices to show $`W_l+W_u-W(n,j)\ge7`$.

At any order $`s`$, writing $`A_s=(s^3-s)/6`$, we have

```math
A_s-5s/2\le W(s,i)=A_s+i(s-i)-(3(s-i)+v_{s,i})/2\le A_s+s^2/4.
```


For $`j<n`$ this gives a surplus at least $`A_n-n(n-1)-5(n-1)-n^2/4`$, greater than 7 at 11 and increasing thereafter. For $`j=n`$ use $`W(s,s)=A_s-\lfloor s/2\rfloor`$. The surplus equals $`A_{n-1}-(n-1)^2-\lfloor(n-1)/2\rfloor+1`$, again greater than 7 for $`n\ge11`$.

For the two initial orders, [check.py](check.py) computes the exact sets. Start with score 0 at vertex 0 on the empty subset of positive labels. From a subset and last label $`a`$, append each unused $`b`$ and add $`ab`$ to every reachable score. Induction on the subset size proves that the resulting bit sets contain exactly the attainable scores. The check compares every bit set at the full subset against the formula.

## Free endpoints and cycles

For $`n\ge6`$ the unrestricted scores fill precisely

```math
[A+\lfloor n/2\rfloor,\ 2A+(n-1)(n-2)/2].
```


Indeed $`D^2+j\ge n`$ and $`U(n,j)\le U(n,1)`$. For $`n\ge9`$ take $`j=n`$ up to $`2A-6`$ and $`j=1`$ from $`A+(n^2+\epsilon-2)/2`$ through the maximum. These intervals overlap. The checker handles $`6\le n\le8`$.

For cyclic orderings of $`1,\ldots,n+1`$, add $`(n+1)^2`$ to the entire interval. To see this, close the path on $`1,\ldots,n`$ through 0 and increase all labels by one. Every cycle arises this way.

The unrestricted extrema are known. See [OEIS A026035](https://oeis.org/A026035), [A101986](https://oeis.org/A101986) and [Chen et al., Sections 2–3](https://arxiv.org/abs/2606.16775). The interval method is related to [Luke Michael Ayre and LuminaBench's proof](https://github.com/LuminaBench/solved-conjectures/blob/main/solves/neighboring-products-plus-one/paper.tex) of Sun's part (i), dated 27 November 2026. They extend paths at both ends of an interval and use finite initial orders. In particular the last lower-end operation above is their extension after shifting the alphabet. Here we determine the exact intervals and gaps with a variable prescribed last entry.

See [the arithmetic consequences](POWERS.md) and [the verification report](VERIFICATION.md) for the scope of the checks.
