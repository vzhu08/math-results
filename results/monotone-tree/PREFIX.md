# Prefixes and weights for the binary tree

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · v1 · 13 December 2026

We prove the estimates on the first levels used in [the construction](CONSTRUCTION.md). Use the [notation of the theorem](README.md), with $`n\to\infty`$ and $`p_n=d/n\to p`$. Fix a small positive $`\gamma<\tau`$. All asymptotics below allow constants depending on $`\gamma`$.

## 1. A tree on few coordinates

Put

```math
 k=\lfloor 2.65\log n\rfloor,\qquad w=\lfloor 1.27\log n\rfloor,
 \qquad M=(2p_n)^k .
```

For all sufficiently large $`n`$,

```math
 k2^w=o(n),\quad M\ge n^{1.1},\quad p_n^{-k}\le n^{0.70},
 \quad k2^{-w}p_n^{-k}=o(1).
 \tag{3}
```

These follow already from $`0.772<p<0.774`$, obtained by substitution in the entropy equation.

On the first $`k`$ levels give each edge entering level $`i`$ the coordinate consisting of $`i`$ and the last $`\min(i,w)`$ letters of the string reached. This takes at most $`k2^w`$ coordinates. Map every node to the set of coordinates on its path. We can read the last bit at every level and hence recover the string. Translation by bitwise exclusive-or with a fixed $`k`$-bit string induces a permutation of the coordinates, acting transitively on the $`2^k`$ images at depth $`k`$.

For a string $`y`$ of length $`k`$ write $`S_y`$ for its image. For $`T\subseteq[n]`$ let

```math
          X_k(T)=\#\{y:S_y\subseteq T\},\qquad g(T)=X_k(T)/M .
```

Thus $`0\le g(T)\le p_n^{-k}`$. Take $`U`$ uniform among the $`d`$-sets. A specified collection of $`r\le 2k`$ coordinates lies inside $`U`$ with probability

```math
       (d)_r/(n)_r=p_n^r(1+O(k^2/n)),
```

using falling factorials. In particular $`\mathbb E g(U)=1+o(1)`$.

## 2. Usable proportion

We claim that for a sufficiently small **fixed** $`a>0`$ and all large $`n`$,

```math
             \frac{\mathbb E[g(U)/(a+g(U))]}{\mathbb E g(U)}
                       \ge \tau-\gamma .
 \tag{4}
```

For a fixed $`l\le k`$ let $`g_l`$ denote the corresponding normalized count at depth $`l`$, using denominator $`(2p_n)^l`$.

To compute the second moment, take two independent uniform strings $`y,y'`$ of length $`k`$. If $`D`$ is the number of common coordinates, then

```math
       \mathbb E g(U)^2=(1+O(k^2/n))\,\mathbb E_{y,y'} p_n^{-D}.
```

Let $`R`$ be their common prefix length. The probability that $`D>R`$ is at most $`k2^{-w}`$ since a coincidence after a mismatch needs a run of $`w`$ equal bits. The error upon replacing $`D`$ by $`R`$ is $`o(1)`$ by (3). Since $`\Pr(R\ge i)=2^{-i}`$ for $`0\le i\le k`$ and $`2p>1`$,

```math
               \mathbb E g(U)^2\to
          B_\infty=\sum_{i\ge0}2^{-i-1}p^{-i}<\infty .
```

For mixed lengths $`l,k`$ with fixed $`l`$, common coordinates are exactly the initial common prefix up to $`l`$ for large $`n`$. Thus both $`\mathbb E[g_l(U)g(U)]`$ and $`\mathbb E g_l(U)^2`$ tend to

```math
                 B_l=\sum_{i=0}^{l-1}2^{-i-1}p^{-i}+(2p)^{-l}.
```

Consequently the limiting squared distance between $`g_l`$ and $`g`$ is $`B_\infty-B_l\to0`$.

On the infinite binary tree, open edges independently with probability $`p`$. Let $`W_l`$ be the number of open paths from the root to level $`l`$ divided by $`(2p)^l`$. For fixed $`l`$, the variable $`g_l(U)`$ converges in distribution to $`W_l`$ since the finitely many edge coordinates are all distinct and sampling without replacement has the Bernoulli limit. The $`W_l`$ have mean one, second moment $`B_l`$ by the same common-prefix calculation and conditional expectation $`W_l`$ at depth $`l`$ for each later normalized count. They are Cauchy in $`L^2`$ and have a nonnegative limit $`W`$ in that space with mean one. By considering the first two edges,

```math
            W=(I_0 W^{(0)}+I_1 W^{(1)})/(2p)
```

in distribution, where the independent factors are two Bernoulli bits and two copies of the limit. Hence $`\Pr(W>0)`$ is the positive solution of $`s=1-(1-ps)^2`$, equal to $`\tau`$.

For fixed $`a>0`$, the function $`x/(a+x)`$ is bounded and Lipschitz on $`[0,\infty)`$. Approximating on both sides by depth $`l`$ and then sending $`l`$ to infinity gives

```math
         \mathbb E[g(U)/(a+g(U))]\to \mathbb E[W/(a+W)] .
```

The latter tends to $`\tau`$ as $`a`$ decreases to zero. This proves (4).

## 3. Weights on extensions

Fix such an $`a`$. For $`|S|\le d`$ define

```math
            h(S)=\mathbb E[1/(a+g(U))\mid S\subseteq U].
```

For $`|S|\ge d`$ use $`h(S)=1/(a+g(S))`$, agreeing at equality. In particular, for $`|S|<d`$ the average of $`h`$ over immediate supersets of $`S`$ is $`h(S)`$. We use the following bounds.

**Initial weights.** For every depth-$`k`$ node,

```math
                  h(S_y)\ge\tau-\gamma.
 \tag{5}
```

Indeed these values agree by transitivity, and averaging over $`y`$ gives exactly the left side of (4) by counting paths inside $`U`$. For every $`T`$,

```math
                       h(T)X_k(T)\le M ,
 \tag{6}
```

since $`g`$ is nondecreasing under inclusion.

**Range.** For all $`S,T`$ the ratio $`h(T)/h(S)`$ is $`O(n^{0.70})`$. If $`|S|=O(\log n)`$ this improves to $`O(1+|S|)`$. The first estimate follows from (3) and $`h(T)\le 1/a`$. For the second, condition on $`S\subseteq U`$. Each specified collection of $`r`$ extra elements belongs to $`U`$ with probability at most $`p_n^r`$. Thus the conditional mean of $`g(U)`$ is at most

```math
                     \mathbb E_y p_n^{-|S\cap S_y|}.
```

To have at least $`t`$ common elements there must be a match at some depth at least $`t`$. Each specified coordinate there has probability at most $`2^{-\min(t,w)}`$ of being used. So the display is bounded by

```math
             1+|S|\sum_{t=1}^k p_n^{-t}2^{-\min(t,w)}
                   =O(1+|S|),
```

by (3). Jensen's inequality for the reciprocal proves the claim.

**Short extensions.** Uniformly for $`S\subseteq T`$ with $`|T|-|S|=O(1)`$ and $`|S|\le d`$,

```math
                            h(T)\le(1+o(1))h(S).
 \tag{7}
```

To see this, let $`U_T`$ be a uniform $`d`$-superset of $`T`$ if $`|T|\le d`$, or $`T`$ otherwise. Couple it with a uniform $`d`$-superset $`U_S`$ of $`S`$ by using the same random ordering of $`[n]`$ to fill each base to size $`d`$, skipping elements already there. Then $`|U_S\setminus U_T|\le |T|-|S|`$. Conditional on $`U_T`$, the elements outside $`U_T`$ are exchangeable, so each has probability at most $`(|T|-|S|)/(n-|U_T|)`$ of being added in $`U_S`$. For each path to occur in $`U_S`$ but not $`U_T`$ some such coordinate is necessary. Thus

```math
              \mathbb E[g(U_S)\mid U_T]\le g(U_T)+O(kp_n^{-k}/n).
```

Jensen gives a conditional lower bound on the mean reciprocal of $`a+g(U_S)`$, at least $`(1-o(1))/(a+g(U_T))`$ since $`a`$ is fixed. Averaging proves (7).

For the final step we also need the average of $`h(T)`$ over uniform $`(d+r)`$-supersets $`T`$ of $`S`$ when $`|S|=d-1`$ and $`r\ge0`$ is fixed. It is

```math
                          (1+o(1))h(S)
 \tag{8}
```

uniformly. First choose a uniform $`d`$-superset $`U_S`$, then add $`r`$ random extra elements. The reciprocal cannot increase. Its conditional mean is at least $`(1-o(1))/(a+g(U_S))`$ by the same path bound and Jensen. This proves (8).
