# Forcing Euclidean distance to spread across blocks

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · 13 December 2026

Let $`b`$ tend through integers. Suppose $`m`$ is polynomially bounded in $`b`$, let $`D=mb`$, and split $`\mathbb R^D`$ into $`m`$ blocks of $`b`$ coordinates. Write $`x_i`$ for block $`i`$ and use the Euclidean norm in every dimension. Fix a set of at most $`\exp(O(Db))`$ points and a distance $`R>0`$.

**Lemma.** There is a coloring with at most $`\exp(O(D/b))`$ colors such that same-colored points $`x,y`$ satisfy

```math
 \max_i\|x_i-y_i\|\ge R
 \quad\Longrightarrow\quad
 \|x-y\|^2\ge mR^2/b^2 .
```


**Proof.** Use

```math
             r=\sqrt m\,R/16,\qquad h=\sqrt m\,R/b.
```

In a ball of radius $`r`$, the offsets from the center that have norm at most $`R/4`$ in **each** block occupy at least half the volume for large $`b`$. To see this, take a vector $`Z`$ of $`D`$ independent standard normal variables. Its direction is uniform on the sphere. Except with probability $`o(1)`$,

```math
               \|Z\|^2\ge D/2,\qquad \max_i\|Z_i\|^2\le 4b.
```

Indeed the exponential moment of the sum of $`k`$ independent squared standard normals is $`(1-2t)^{-k/2}`$ at $`t<1/2`$, by the Gaussian integral. Apply Markov with $`t=-1/2`$ and $`t=1/4`$ respectively and sum over the polynomially many blocks. Thus in these directions the largest block norm at radius $`r`$ is at most $`r\sqrt{8/m}<R/4`$. The same holds at smaller radii.

For one trial sample a sequence of independent centers uniformly in a cube containing the balls of radius $`r+h`$ around all the points. At each point $`x`$ find the first center within $`r+h`$. It exists almost surely and is uniform on that ball about $`x`$. Call the trial good at $`x`$ if this center is within $`r`$ and its distance in each block from $`x`$ is at most $`R/4`$. The probability is at least

```math
             \tfrac12 (1+16/b)^{-D}\ge\tfrac12 e^{-16D/b}.
```

If $`m\le b^2`$ a single block gives the lemma with one color. Otherwise take $`\lceil\exp(20D/b)\rceil`$ independent trials. At any one point the failure probability is at most $`\exp(-e^{4m}/2)`$. This covers all points with positive probability by the bound on their number.

Give each point the index of one good trial. If $`x,y`$ have the same color and $`\|x-y\|< h`$, the earlier of their two first centers is also within $`r+h`$ of the other point. Hence the first centers agree and all block distances are at most $`R/2`$. This proves the implication.

The coloring uses no record of the center itself. Its cost permits separate choices at $`O(b)`$ different distances with total log cardinality $`O(D)`$.
