# Simultaneous cube counts in the partition

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · v3 · 13 December 2026

We prove the Gowers estimates for [the progression-free partitions](PARTITIONS.md). The separate [moment estimate](MOMENTS.md) supplied the individual Fourier bounds. Here we use low moments of **pairs of cubes**. Treating one cube in isolation would leave a loss in passing to all the cells.

## 1. The claim off the coordinate hyperplanes

Use $`G=\mathbb Z/N\mathbb Z`$, $`L=\log N`$, $`s=k-2`$ and the digit vectors $`v(x)`$ in the main proof. In particular their first entry is one, the entries are bounded by $`q=\lceil\exp(L^{1/3})\rceil`$ and one fixed integral linear form on these vectors equals $`m_0 x\bmod N`$ for a fixed positive integer $`m_0`$. They are injective on the given first cell $`B`$. Let $`P`$ and the centered interval test $`F`$ be as in [the moment estimate](MOMENTS.md), extended by zero off $`B`$. Thus $`F=1_A-\alpha 1_B`$ for the final cell $`A`$. All coefficients of $`P`$ are sampled together. The $`2r`$-th moment parameter from that estimate is not used here.

For $`2\le j\le s`$ define

```math
 Z_j=\frac{1}{N^{j+1}}
      \sum_{\substack{x,h_1,\ldots,h_j\in G\\h_1,\ldots,h_j\ne0}}
       \prod_{\omega\in\{0,1\}^j} F(x+\omega\cdot h).
```

Vertices may still repeat. We claim

```math
             \mathbb E_P Z_j^2 \le
      q^{O(1)}\left(\frac{\alpha^{2^j+2}}{N^2}+\frac1{N^3}\right).
 \tag{1}
```

The constants can depend on the fixed pattern family. This is enough because $`\alpha`$ decays much faster than every fixed power of both $`1/q`$ and the first density $`\beta`$, while $`\alpha=N^{-o(1)}`$.

## 2. Relations of the two cubes

Consider a term of the square. Discard terms with any vertex outside $`B`$. There are $`n=2(j+1)`$ group variables (the two starting points and both lists of steps), ordered in two blocks. Use the formal columns $`w_{\ell,\omega}\in\mathbb Q^n`$ given by $`(1,\omega)`$ in the block of cube $`\ell`$ and zero elsewhere. Their dot products with the group variables give the actual arguments $`x_{\ell,\omega}`$ modulo $`N`$.

Write $`W`$ for the matrix of these columns and $`V`$ for the corresponding matrix of the $`v(x_{\ell,\omega})`$. Over $`\mathbb Q`$ let

```math
         R=W(\ker V),\qquad a=\dim R,\qquad E=\mathbb Q^n/R .
```

The rule sending each actual column to its formal image in $`E`$ extends linearly on their span, since all relations have been accounted for. We may therefore pull linear forms on $`E`$ back to the actual columns. The sum of the two start coordinates gives a linear form taking value one on all formal images, since the first row of $`V`$ consists of ones.

There are at most

```math
                        q^{O(1)}N^{n-a}
 \tag{2}
```

choices of the variables at a given $`a`$. In fact, $`\ker V`$ has a basis of integer relations with entries bounded by $`q^{O(1)}`$. Use pivot columns, solve on an invertible row minor for each nonpivot column and clear its determinant. The number of columns is fixed independently of $`N`$. Choose $`a`$ independent images of these relations under $`W`$. The number of possible lists of images is $`q^{O(1)}`$. Each image has dot product zero modulo $`N`$ with **$`m_0`$ times** the list of variables, by applying the specified integral form. Choose a nonzero minor in $`a`$ columns of this system over the integers. Once the other variables are fixed, multiplication by the adjugate gives at most $`q^{O(1)}`$ choices for those $`a`$ variables. Indeed a nonzero determinant times a fixed power of $`m_0`$ has absolute value $`q^{O(1)}`$, bounding the number of solutions per scalar congruence. This argument includes composite moduli. It does not require that the minor be invertible modulo $`N`$.

We will count the rank of the feature columns, the monomials of degree $`s`$ on $`V`$. It equals the dimension of the space of evaluation vectors of polynomials of degree at most $`s`$ on the digit vectors, since the first coordinate is one. In particular every evaluation constructed with the formal images is available. An evaluation supported at just one of the $`2^{j+1}`$ positions makes the expectation zero by the independence argument in [MOMENTS §1](MOMENTS.md). If the feature rank is at least $`u`$, the absolute expectation is at most $`(2\alpha)^u`$, by retaining $`u`$ independent factors.

## 3. Rank according to the number of relations

Let $`E_1,E_2`$ be the images of the two coordinate blocks in $`E`$. If a block injects, its formal vertices are a full Boolean cube in homogeneous coordinates. Arbitrary functions there are realized by polynomials of degree at most $`j`$ via products of factors $`t_i`$ and $`1-t_i`$.

**At most one relation.** If $`a\le1`$, some block injects, say the first, and $`\dim(E_1\cap E_2)\le1`$. Choose a linear form on $`E`$ vanishing on $`E_2`$ and on some first-cube vertex $`u`$, but nonzero on another first-cube vertex $`v`$. This is possible since $`j+1\ge3`$ and the first vertices span $`E_1`$. On the first cube there is a polynomial of degree at most $`j-1`$ supported precisely on $`u,v`$. Combine the two Boolean indicator polynomials with nonzero coefficients canceling their top monomial. Extend the coordinate forms from $`E_1`$ to $`E`$. Multiplying by the linear form just chosen isolates $`v`$, so the term has expectation zero.

**Two relations and an injected block.** Suppose $`a=2`$ and the first block injects. The feature rank on it is $`2^j`$. Since $`\dim E=2j>j+1`$, some linear form vanishes on $`E_1`$ but is nonzero somewhere on the second cube. Its nonzero positions there contain two distinct actual digit vectors. Otherwise, since the form pulls back to the actual vectors, the only values on the second cube would be $`0`$ and one nonzero constant (possibly only the latter). Such an affine function on a Boolean cube is constant or depends on just one bit. Indeed two nonzero coefficients give at least three distinct values on the corresponding square over $`\mathbb Q`$. The nonzero positions therefore contain a full edge as $`j\ge2`$. Its two arguments are different by the step condition, and $`v`$ is injective on $`B`$. This is a contradiction.

The linear form and its product with a coordinate distinguishing two such vectors give two independent evaluations vanishing on the first block. Thus the total rank is at least $`2^j+2`$.

**Two relations and neither block injects.** Then the two images have dimension $`j`$ each and are in direct sum. In each block the single lost direction has zero start coordinate by the common first row of $`V`$. In particular we may choose $`j-1`$ independent step directions there. Using the start coordinate of this block as a homogeneous coordinate, its vertices project to a full $`(j-1)`$-cube and a translate of that cube by the remaining step. These coordinates can all be taken zero on the opposite block.

Each block contributes at least $`2^{j-1}+1`$ independent evaluations supported in it. Indeed we can interpolate on the first $`(j-1)`$-cube using products of $`j-1`$ linear factors, replacing one by the homogeneous coordinate when needed to homogenize constants. If the translate is by a nonzero vector, it has a point outside that cube since a finite set over $`\mathbb Q`$ cannot have a nonzero translation period. Some coordinate $`t`$ there is neither zero nor one. The polynomial $`t(t-e)`$, with $`e`$ the block's start coordinate, gives an extra evaluation vanishing on the first cube. If the translating vector is zero, the two copies of the same formal vertex correspond to different actual vectors along a nonzero step. Multiply a distinguishing actual coordinate by $`e`$. This separates those two positions while every evaluation coming from the formal cube agrees on them. These additional polynomials have degree two, which is allowed.

Again the rank is at least $`2^j+2`$. Finally $`a\ge3`$ costs at most $`q^{O(1)}N^{n-3}`$ terms by (2) with the trivial bound one per term. This proves (1) upon normalization.

## 4. Restoring the zero steps

Put $`\rho_0=\alpha\beta`$. There are $`1/\rho_0`$ cells. By (1), the union bound for $`|Z_j|>\rho_0^{2^{j-1}}/(NL)`$ costs at most

```math
    L^2q^{O(1)}
    \left(\alpha\beta^{-2^j-1}+\frac{1}{N\rho_0^{2^j+1}}\right)=o(1)
```

for each of the finitely many $`j`$. We can impose this simultaneously with the Fourier estimates of the main proof.

We prove by induction that

```math
                    \|F\|_{U^j}^{2^j}
                     =(j+o(1))\rho_0^{2^{j-1}}/N
 \tag{3}
```

for $`2\le j\le s`$, uniformly over cells. The Fourier estimate at zero gives $`|\mathbb E_G F|=o(\rho_0)`$. At each step the $`j`$ hyperplanes $`h_i=0`$ contribute in total

```math
                \frac jN \|F^2\|_{U^{j-1}}^{2^{j-1}}+O_j(N^{-2}),
```

since the product on one such hyperplane repeats each factor twice, and intersections of two hyperplanes have proportion $`1/N^2`$. We use $`\|g\|_{U^1}=|\mathbb E_G g|`$. Now

```math
               F^2=(1-2\alpha)F+\alpha(1-\alpha)1_B .
```

By the induction hypothesis (or the mean estimate when $`j=2`$), $`\|F\|_{U^{j-1}}=o(\rho_0)`$. The first-cell estimates give $`\|1_B\|_{U^{j-1}}=(1+o(1))\beta`$. Thus $`\|F^2\|_{U^{j-1}}=(1+o(1))\rho_0`$ by both triangle inequalities. The bound for $`Z_j`$ supplies the remaining term in (3).

Finally $`1_A-\rho=F+\alpha(1_B-\beta)+(\rho_0-\rho)`$, where $`\rho=|A|/N`$. The [first-cell and size estimates](PARTITIONS.md) make the last two terms $`o(\sqrt{\rho_0}\,N^{-1/2^j})`$ in $`U^j`$. Since $`\rho/\rho_0\to1`$ uniformly, this proves the asserted norm asymptotics.
