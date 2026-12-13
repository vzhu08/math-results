# Progression-free partitions with small Fourier coefficients and random-scale cube counts

**Vincent Zhu (research direction) and OpenAI Codex (mathematical construction and writing)**

v3 · 13 December 2026 · Proposed proof for review

[High moments](MOMENTS.md) · [Pairs of cubes](CUBES.md) · [Coloring input](ADAPTIVE.md)

## 1. Statement

For every sufficiently large $`N`$ we can partition $`\mathbb Z/N\mathbb Z`$ into $`N^{o(1)}`$ nearly equal cells, each with **no four-term progression of nonzero step**. At the same time every cell has maximum nontrivial Fourier coefficient at most the square root of its size times $`\exp(O(\sqrt{\log N\log\log N}))`$. Its centered fourth Fourier moment has the leading term of a random set. Here is the more general result.

Let $`k\ge4`$, $`s=k-2`$ and let $`\mathcal A`$ be a fixed nonempty finite family of strictly increasing integer $`k`$-tuples. Include $`(0,1,\ldots,k-1)`$, adjoining it if necessary. For each $`a\in\mathcal A`$ fix nonzero integer interpolation weights $`\lambda_i`$ proportional to $`1/\prod_{l\ne i}(a_i-a_l)`$, for instance with denominators cleared and their common factor removed. Keep these choices fixed. Take $`N`$ sufficiently large, prime if $`k>4`$. Write $`G=\mathbb Z/N\mathbb Z`$, $`L=\log N`$ and $`e_N(u)=\exp(2\pi\mathrm i u/N)`$. All constants may depend on the family and these weights.

There is a coloring $`f`$ of $`G`$ by a finite abelian group of size

```math
      M\le \exp(C L^{7/8}(\log L)^{5/8})
```

with the following properties.

1. For every tuple, whenever the $`x+a_i d`$ are distinct in $`G`$,

```math
                    \sum_i \lambda_i f(x+a_i d)\ne0 .
 \tag{1}
```

For the consecutive tuple this holds for **every** $`d\ne0`$. In particular no cell contains such a pattern. For the four consecutive terms it also forbids the pattern of colors $`a,b,b,a`$.
2. Uniformly for every cell $`A`$, writing $`\rho=|A|/N`$,

```math
     \left||A|-N/M\right|+
       \max_{\xi\ne0}\left|\sum_{x\in A}e_N(\xi x)\right|
         \le \sqrt{N/M}\exp(O(\sqrt{L\log L})).
 \tag{2}
```

3. Simultaneously for all cells and $`2\le j\le s`$,

```math
             \|1_A-\rho\|_{U^j}^{2^j}
                    =(j+o(1))\,\rho^{2^{j-1}}/N .
 \tag{3}
```

Here the norm to the power $`2^j`$ averages the product at all $`x+\omega\cdot h`$, $`\omega\in\{0,1\}^j`$, over independent uniform $`x,h_1,\ldots,h_j\in G`$, conjugating the factors of odd parity. At $`j=2`$ this is the sum of fourth powers of the **normalized** absolute Fourier coefficients. In (3) the leading term comes entirely from the $`j`$ choices of a zero step, as for independent Bernoulli sampling at this density. Indeed in that model any term with a vertex occurring just once has centered expectation zero. Off the zero steps, a single coincidence relation up to sign leaves a singleton (at least two coordinates occur in the relation). Two independent relations cost $`O_j(N^{-2})`$ by minors of bounded size. This also explains the leading constant for the centered Bernoulli test about its prescribed mean.

Each cell for $`k=4`$ has $`(1+o(1))\rho^3N^2`$ ordered three-term progressions. In the Fourier formula the nonzero frequencies contribute $`O(\rho\max_{\xi\ne0}|\widehat{1_A}(\xi)|)`$ with normalized coefficients. Take one factor at $`\xi`$ in supremum and apply Cauchy–Schwarz and Parseval to the others at $`\xi,-2\xi`$, since multiplication by two has fibers of size at most two.

This also explains why the partition itself cannot give the three-color condition of [Erdős 160](https://www.erdosproblems.com/160). Restrict to the integer interval $`I=[0,N/2)`$. In the normalized three-term count, replacing $`1_A1_I`$ by $`\rho 1_I`$ in all three slots changes it by $`N^{-1/2+o(1)}`$ by the same argument. Indeed the Fourier maximum of $`(1_A-\rho)1_I`$ is at most that of $`1_A-\rho`$ times $`O(\log N)`$ by the interval estimate in §4. The main term is $`\gg\rho^3`$, since $`I`$ contains $`\gg N^2`$ triples. Their midpoint equation cannot wrap. Thus there is a monochromatic nonconstant integer triple here, and in increasing order it extends to four terms in $`[0,N)`$ with at most two colors.

### Relation to previous work

[Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106) relate symmetric colorings to uniform sets with few progressions. [Cinna Davis and GPT-6.2 Astra](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/) give a subpolynomial coloring and a simultaneous transfer, answering the fixed-density question of Ruzsa. We use their [interpolation, circle bins and interval heights, §§1–2 at revision febd5dbf0](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/density.md). Our earlier [fixed-density consequence](UNIFORM.md) and [improved rate](ADAPTIVE.md) use their transfer.

Here the cell density tends to zero with $`N`$. We eliminate the patterns in (1) altogether. We use two polynomial tests. The first ensures that digits lift to affine functions on the surviving patterns. This lets us choose a random polynomial in **all the digits** in the second test. Its high moments and pairs of cubes give (2) and (3) for all cells of a partition at once. No claim about historical priority or optimality of the number of cells is intended.

## 2. Encoding labels

Translate each tuple to start at zero, and let $`H`$ be the largest span, $`m`$ the lcm of all positive within-tuple differences and $`W=\max_{a\in\mathcal A}\sum_i|\lambda_i|`$. The weights for each tuple annihilate every polynomial of degree at most $`s`$ in its nodes by Lagrange interpolation. They have no nonempty proper prefix of sum zero. In fact the sum over the first $`t<k`$ nodes, up to a nonzero constant, is the divided difference there of $`\prod_{i>t}(z-a_i)^{-1}`$. Its derivative of order $`t-1`$ has constant nonzero sign throughout that interval by the product rule, so the mean value formula for divided differences applies.

For a labeling with $`R`$ symbols choose distinct displacements $`\theta(c)\in[0,1/(4mW)]`$ on the grid of denominator

```math
          J=4mW(2+R^2+|\mathcal A|R^k)
```

such that $`\sum_i\lambda_i\theta(c_i)=0`$ forces

```math
                 \sum_{i:c_i=c}\lambda_i=0
                         \quad\text{for every label }c .
 \tag{4}
```

Choose the numerators independently and uniformly from $`0`$ through $`J/(4mW)-1`$. Each unwanted equality has probability at most $`4mW/J`$ by fixing all but one numerator with nonzero total coefficient. The same bound handles duplicate labels' displacements, and a union bound proves existence.

For any integer $`T>2WJ`$ encode a label $`c`$ and a phase $`y\in\mathbb T`$ by

```math
          \lfloor T\{y-\theta(c)\}\rfloor\in\mathbb Z/T\mathbb Z .
```

If the phases have weighted sum zero on the circle and the codes have weighted sum zero modulo $`T`$, then $`\sum_i\lambda_i\theta(c_i)`$ is within $`W/T`$ of an integer. Its absolute value is at most $`1/4`$ and it lies on the grid of denominator $`J`$, so it is zero and (4) holds.

## 3. Two tests and exclusion of patterns

Set $`q=\lceil\exp(L^{1/3})\rceil`$ and let $`D`$ be the least integer with $`q^D\ge m^2 N`$. Write $`z(x)`$ for the least nonnegative representative of $`mx\bmod N`$. Take $`v(x)`$ to be a leading one and the $`D`$ base-$`q`$ digits of $`m z(x)`$, including leading zeros. One fixed integer linear form on these vectors equals $`m^2 x`$ modulo $`N`$.

Use the bin $`b(u)=\lfloor 4Hm\{u\}\rfloor`$. The first label $`c_0(x)`$ records

```math
                b(x/N),\qquad
                b(z(x)/q^t)\quad(1\le t\le D).
```

Its log cardinality is $`O(D)`$. For the first color $`f_0`$ apply §2 with this label, phase $`x^s/N`$ modulo one and modulus $`T_0=\lceil\exp(C_0D)\rceil`$. Here $`C_0`$ is a sufficiently large fixed constant.

The following is the bin argument of Davis applied at each digit. If points $`u_i=u+a_i t`$ on the circle satisfy (4) for their bins, then $`\{m u_i\}`$ are affine over the reals in $`a_i`$. Indeed some bin contains two positions. With node difference $`l`$, the distance of $`lt`$ from an integer is less than $`1/(4Hm)`$. Since $`l`$ divides $`m`$, the shortest lift of $`mt`$ has absolute value less than $`1/(4H)`$. The lifted points therefore have span less than $`1/4`$. If an integer boundary cuts them, the two sides have fractional parts in opposite halves. The bin of $`u_i`$ determines the half containing $`\{mu_i\}`$, so this gives a nonempty proper prefix of zero weight, a contradiction.

Suppose now that the weighted sum of $`f_0`$ is zero on a tuple. The phase condition holds by interpolation. Thus (4) holds at every bin separately. The first bin shows that $`z(x_i)`$ are affine in $`a_i`$, where $`x_i=x+a_i d`$. Applying the same argument at each remaining bin gives that $`\{m z(x_i)/q^t\}`$ are affine. The successive digits, obtained by multiplying one fractional part by $`q`$ and subtracting the preceding one (using zero at $`t=0`$), are affine too.

On each first cell $`B=\{f_0=b_0\}`$ the map $`v`$ is injective. If two distinct arguments have equal $`z`$, their separation on the normalized circle is at least $`1/m`$ and their first labels differ. Their phases differ by a multiple of $`1/m`$ on the circle, because their integer difference times $`m`$ is divisible by $`N`$. The distinct displacements lie within $`1/(4mW)`$ of one another and are separated by at least $`1/J`$ for the first grid. They cannot give equal codes.

For the second label $`c_1(x)`$ use [the fixed-span coloring](ADAPTIVE.md) of the integers $`m z(x)`$ in $`[0,m^2 N)`$, translated by one if needed. Its log cardinality is $`O(L^{7/8}(\log L)^{5/8})`$. Set $`P`$ to be a homogeneous polynomial of degree $`s`$ with independent uniform circle coefficients on the input $`v(x)`$, evaluated modulo one. Use §2 with this label, phase $`P(v(x))`$ and

```math
                T_1=\left\lceil\exp(C_1 L^{7/8}(\log L)^{5/8})\right\rceil
```

for sufficiently large fixed $`C_1`$. The coloring is $`f=(f_0,f_1)`$ with $`M=T_0T_1`$.

If the weighted sum of both colors vanishes, the digit affinity from the first test makes the weighted sum of the second phases vanish. This holds on the circle because each monomial has integer values and its weighted sum is zero over the integers. Consequently (4) holds for $`c_1`$. If the affine integers $`m z(x_i)`$ are nonconstant, divide their node differences from the first node by the gcd of the node differences. The rescaled step is integral by Bézout's identity. Thus the coloring gives at least $`k-1`$ distinct labels, including a singleton, which contradicts (4).

So $`z(x_i)`$ is constant. Any distinct group arguments among these positions now have different first labels, by their separation. Therefore every group of identical arguments has total weight zero. This proves (1) for distinct arguments. In the consecutive case, if $`d`$ has order $`u>1`$ then the sums in each index class modulo $`u`$ would all be zero. The weight polynomial is proportional to $`(1-X)^{k-1}`$, which does not vanish at a primitive $`u`$-th root of unity. This proves the additional assertion for all moduli under consideration. No probabilistic estimate was needed for (1).

## 4. The first cells

Put $`\beta=1/T_0`$ and $`\alpha=1/T_1`$. We claim for every $`B`$ that

```math
 \begin{aligned}
 \max_\xi|\widehat{1_B-\beta}(\xi)|
   &\le N^{-1/2}\exp(O(D\log L)),\\
 \|1_B-\beta\|_{U^j}
   &\le N^{-1/2^j}\exp(O(D\log L))\qquad(2\le j\le s),
 \end{aligned}
 \tag{5}
```

where $`\widehat g(\xi)=\mathbb E_{x\in G}g(x)e_N(-\xi x)`$. This implies $`|B|=(1+o(1))\beta N`$.

Each first label class has indicator of Fourier $`\ell^1`$ norm at most $`\exp(O(D\log L))`$. Indeed an interval on a cyclic group of order $`Q`$ has normalized Fourier coefficients bounded by one at zero and $`O(1/|a|)`$ for nonzero least absolute representatives $`a`$, by the geometric sum. Each bin test of $`z/q^t`$ is periodic on integers with period $`q^t`$ and restricts to an interval of residues in this period. When restricting its argument to $`[0,N)`$, each frequency $`e^{2\pi\mathrm i \gamma z}`$ costs $`O(\log(2N))`$ in Fourier $`\ell^1`$ on $`G`$, again by the geometric sum, bounding individual coefficients by $`\min(1,1/(2N\|\gamma-a/N\|_{\mathbb T}))`$ with the value one at coincidence. Composition with $`x\mapsto mx`$ cannot increase the norm. Thus multiplying the $`D+1`$ tests costs at most $`(O(L^2))^{D+1}`$ by convolution.

On a fixed label class the first test is $`x^s\bmod N`$ in a cyclic interval containing $`\beta N+O(1)`$ residues. Expand this interval in Fourier series on $`G`$. The constant coefficient differs from $`\beta`$ by $`O(1/N)`$, and all other coefficients have the harmonic bounds just given. For a prime $`N>s`$ and $`a\ne0`$, every linear twist of $`e_N(ax^s)`$ has mean $`O_s(N^{-1/2})`$ by the [Weil bound for complete polynomial sums](https://doi.org/10.1080/00029890.2021.1943117). Its $`U^j`$ norm to the power $`2^j`$ is $`O_s(1/N)`$. In fact, take $`j-1`$ differences and average the absolute square of the mean in $`x`$. A zero difference step costs $`O_s(1/N)`$ in probability. Otherwise the polynomial in $`x`$ has nonzero leading term of degree $`s-j+1\ge1`$, giving the bound by the same estimate or linear orthogonality.

For general $`N`$ and $`s=2`$ every linear twist of $`e_N(ax^2)`$ has absolute mean at most $`(2\gcd(a,N)/N)^{1/2}`$ by squaring and averaging the linear phase of a difference. The weighted sum of the extra factors over the nonzero frequencies is harmless, since

```math
       \sum_{1\le a<N}\frac{\sqrt{\gcd(a,N)}}a
            \le O(1+L)\sum_{d\mid N}d^{-1/2}
            \le \exp(O(\sqrt L+\log L)).
```

For the last inequality take the Euler product over primes dividing $`N`$ and bound the sum of their inverse square roots by that over the first $`O(L)`$ positive integers. The $`U^2`$ bound follows from the maximum Fourier estimate and Parseval on $`1_B-\beta`$.

These estimates give (5) by the triangle inequality, including the sum over the $`\exp(O(D))`$ label classes. In the prime case one uses the Fourier expansion of their indicators also for the Gowers estimates, so only linear twists of the phases are needed.

## 5. Simultaneous estimates for the final cells

On each first cell $`B`$ and for each fixed second color the membership test is $`P(v(x))`$ in a prescribed interval of length $`\alpha`$ on the circle. That interval includes the shift of the second color index divided by $`T_1`$. Thus we may use [the high moment bound](MOMENTS.md) for

```math
                       F=1_A-\alpha 1_B .
```

All data other than $`P`$ are deterministic. The bound applies since $`|B|\ge N\exp(-O(D))`$ and $`\alpha|B|\to\infty`$. The number of tests over all cells and frequencies is $`MN<N^3`$. With probability $`1-o(1)`$, for all of them,

```math
        N|\widehat F(\xi)|\le
         \sqrt{\alpha|B|}\exp(O(\sqrt{L\log L})).
```

The contribution of $`\alpha(1_B-\beta)`$ in unnormalized sums is $`o(\sqrt{\alpha\beta N})`$ by (5), since $`\log(1/\alpha)\gg D\log L`$ with ratio tending to infinity. This proves (2), in particular $`\rho\sim\alpha\beta`$ uniformly.

The [cube argument](CUBES.md) gives (3) on an event of probability $`1-o(1)`$ together with these estimates. In its notation $`m_0=m^2`$. To check the last centering there, (2) gives $`|\rho-\alpha\beta|\le\sqrt{\alpha\beta/N}\exp(O(\sqrt{L\log L}))`$ and (5) gives $`\alpha\|1_B-\beta\|_{U^j}=o(\sqrt{\alpha\beta}\,N^{-1/2^j})`$. This finishes the proof.

The application uses a written coloring theorem. The geometric, probabilistic, counting and analytic parts of the argument have not been formally verified.
