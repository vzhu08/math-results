# High moments of an interval test on digit vectors

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · v3 · 13 December 2026

This is the maximum Fourier estimate for [the progression-free partitions](PARTITIONS.md). The test intervals may depend arbitrarily on the inputs.

## Statement

Put $`L=\log N`$, $`q=\lceil\exp(L^{1/3})\rceil`$ and let $`D`$ be the least integer with $`q^D\ge cN`$ for a fixed $`c\ge1`$. In particular $`D\asymp L^{2/3}`$. Let

```math
 v(x)=(1,z_1(x),\ldots,z_D(x)),\qquad z_i(x)\in\{0,\ldots,q-1\}
```

be distinct integer vectors indexed by $`x\in B`$, with $`N\exp(-C D)\le |B|\le N`$ for a fixed $`C`$. Let $`P`$ be a random homogeneous polynomial of fixed degree $`s\ge2`$ in $`D+1`$ variables with independent uniform coefficients in $`\mathbb T=\mathbb R/\mathbb Z`$. Only integer inputs are used. For any prescribed intervals $`I_x\subset\mathbb T`$ of common length $`\alpha`$ and complex weights $`|w_x|\le1`$, put

```math
 F(x)=1_{\{P(v(x))\in I_x\}}-\alpha,\qquad
 r=\left\lceil\sqrt{L/\log L}\right\rceil.
```

If $`\alpha |B|\ge1`$, then

```math
 \mathbb E\left|\sum_{x\in B} w_x F(x)\right|^{2r}
             \le (\alpha|B|)^r \exp(O(r^2\log(2r))).
 \tag{1}
```

The constants may depend on $`c,C,s`$. Consequently, with probability $`1-o(1)`$,

```math
       \left|\sum_{x\in B} w_x F(x)\right|
                \le\sqrt{\alpha|B|}\exp(K\sqrt{L\log L})
 \tag{2}
```

simultaneously for at most $`N^3`$ prescribed choices of the data at this dimension, using the same polynomial. This follows by Markov's inequality with a sufficiently large fixed $`K`$.

## 1. A restriction on the rank

The feature column of $`v`$ consists of all its monomials of degree $`s`$. Its entries include all monomials in the digits of degrees at most $`s`$ by using the first coordinate. A subfamily of linearly independent feature columns over $`\mathbb Q`$ has jointly independent uniform polynomial values on the circle. In fact every nontrivial integer combination of their values has vanishing first Fourier coefficient by independence of the coefficients of $`P`$. More generally a column outside the span of the others gives a uniform value independent of all the others together, by the same character calculation.

In the expansion of (1), take $`2r`$ positions, allowing repeated indices. If a feature column is outside the span of the others, the expectation vanishes by centering. Otherwise, for every position there is a rational relation on the feature columns with a nonzero coefficient there. Take a combination of these relations with all coefficients $`\lambda_i`$ nonzero. Such a choice exists since a vector space over $`\mathbb Q`$ cannot be covered by finitely many proper linear subspaces.

Let $`V`$ have the $`2r`$ input columns $`v(x_i)`$, and set $`t=\operatorname{rank}_{\mathbb Q}V`$. The degree-two monomials give

```math
                  V\operatorname{diag}(\lambda)V^{\mathsf T}=0 .
```

Hence the row space is contained in its orthogonal complement for the nondegenerate bilinear form with diagonal $`\lambda`$. It follows that $`t\le r`$. Moreover, $`t`$ independent input columns have independent feature columns by the linear coordinates. The absolute expectation of the product of the centered factors is at most $`(2\alpha)^t`$ by retaining these $`t`$ factors and using $`\mathbb E|F(x)|=2\alpha(1-\alpha)`$.

## 2. Counting the possible input matrices

We show that for each $`1\le t\le r`$ there are at most

```math
                    |B|^t\exp(O(r^2\log(2r)))
 \tag{3}
```

ordered tuples of rank $`t`$. Allowing all arbitrary dependent columns from a $`t`$-dimensional section of the box would lose a factor as large as $`q^{t(2r-t)}`$. We use the size of the lattice of rows instead.

Choose any $`t`$ independent rows and on these rows choose a $`t`$-column minor of largest absolute determinant. After moving these columns to the front, every row is $`(u,uM)`$ for the same rational $`t`$ by $`2r-t`$ matrix $`M`$. Its entries have absolute value at most one by Cramer's rule. There are at most $`2^{2r}`$ choices for the pivot positions. The list of row indices need not be retained.

Set

```math
       \Gamma=\{u\in\mathbb Z^t:uM\in\mathbb Z^{2r-t}\},\qquad
       d=[\mathbb Z^t:\Gamma].
```

At a fixed $`d`$, the number of matrices $`M`$ is at most $`\exp(O(r^2))d^{O(r)}`$. Indeed by triangular Hermite normal form there are at most $`d^{2t}`$ such lattices. One can take at most $`d^t`$ choices for the positive diagonal with product $`d`$, and the off-diagonal entries reduced modulo their respective diagonal entries have at most $`d^t`$ choices altogether. Every column of $`M`$ is in the dual lattice of $`\Gamma`$, which has $`d`$ classes modulo $`\mathbb Z^t`$ by the determinant formula. Each class meets $`[-1,1]^t`$ in at most $`3^t`$ points.

For a fixed $`M`$ there are at most $`|B|^t`$ choices, since the pivot columns determine everything. We need another bound for large $`d`$. The projected rows include $`t`$ independent lattice vectors of sup norm at most $`q`$. Rounding coefficients in this real basis shows that the lattice covers space at sup radius $`tq`$. Thus the number of choices for any row of digits is at most

```math
               \#(\Gamma\cap[0,q]^t)\le ((2t+1)q)^t/d .
```

For example, assign every point to its closest lattice point in sup norm, breaking ties by lexicographic order on the lattice points. This assignment commutes with lattice translations. Each cell has volume $`d`$ by integration over a fundamental domain, and all cells attached to the counted points lie in $`[-tq,(t+1)q]^t`$.

There are $`D`$ digit rows. The first row of ones is fixed. Since $`q^D<cqN`$ for large $`N`$ and $`\log q=O(D)`$, we have $`q^D/|B|\le\exp(O_C(D))`$ with dependence on $`c`$ understood. Hence for

```math
               d\ge d_0=\left\lceil\exp(C' t\log(2t))\right\rceil
```

and a sufficiently large constant $`C'`$, the row bound gives at most $`|B|^t d^{-D/2}`$ choices. Summing with the bound on the number of matrices converges with the required estimate since $`r=o(D)`$. Below $`d_0`$ the number of matrices is already at most $`\exp(O(r^2\log(2r)))`$. This proves (3).

Combining (3) with the rank and expectation bounds and summing over $`t\le r`$ proves (1). The argument uses only the dimension of the row space for the initial exclusion and counts all surviving ranks by an upper bound.
