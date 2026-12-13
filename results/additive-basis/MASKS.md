# Masks for binary digits

Vincent Zhu (research direction) and OpenAI Codex (construction and proof). 13 December 2026.

This note gives the one-coordinate tools for the representation bound. Throughout, a mask is a subset of the residues modulo a power of two, represented by their least nonnegative integers. A label is an extra function on that subset. We use natural logarithms except in bit lengths.

## 1. A label separates two representations

Use either $`S_0=\{3,6,4\}`$ or $`S_1=5S_0`$. Take a large prime $`p\equiv3\pmod8`$ and write $`K=\mathbb F_p`$. In a plane use

```math
U_j(c)=\{(x,ax^2+c):x\in K,\ a\in S_j\}.
```

Two such masks of the **same type** $`j`$ with any two shifts represent every vector. Indeed, before scaling the slopes by 3 or 15 and subtracting the shifts, use $`1,2,4/3`$. For horizontal sum $`h`$, slopes 1 and 2 give vertical sums $`2h^2/3+3t^2`$. Two slopes $`4/3`$ give $`2h^2/3+6t^2`$ by taking inputs $`h/2\pm3t/2`$. Now 2 is a nonsquare. With either choice of types, each target has at most 18 ordered representations, by the quadratic equation for each ordered slope pair. Each affine line meets a mask at most six times. This is the three-parabola construction of Tang, as in [Astronage, Lemma 2.1](https://hexagonmath.org/pdf/2612.00888v1#page=3).

We use the following written result of [Cinna Davis's project](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/), [coloring proof, revision febd5dbf0](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md). For each fixed $`H`$, there is a coloring of $`[0,p)`$ with $`\exp(O_H(\log p/\log\log p))`$ colors such that among terms in this interval at positions in $`[0,H]`$ of a nonconstant integer arithmetic progression there is at most one unordered equal-color pair. Only $`H=60`$ is needed.

At a point record a slope $`a`$ (choose one at zero) and, for the representative $`u`$ of $`ax`$, its color, parity and $`\lfloor 100u/p\rfloor`$. For **different types**, the target and ordered pair of labels determine both points. In fact, if $`(x,y)`$ and $`(x',y')`$ are two different pairs of horizontal inputs with the same labels on the two sides, the equalities of sums imply

```math
a(x+x')=b(y+y'),\qquad x-x'=-(y-y')\ne0 .
```

Let $`u,u',v,v'`$ represent $`ax,ax',by,by'`$. Then $`u+u'=v+v'`$ over the integers by parity and the range. Also $`b(u-u')=-a(v-v')`$ over the integers by the bin sizes. As $`a,b`$ are distinct positive integers at most 30, these are four distinct integers at positions in a progression of span at most 60. To see this, divide the two differences by their gcd, then use half that gcd as step (both differences are even). The two equal-color pairs contradict the coloring property.

## 2. A register of arbitrary bit length

Fix a large integer $`m`$ divisible by 10, and put $`r=4m/5`$. All constants may depend on $`m`$. For a register of size $`P=2^b`$ take $`p\equiv3\pmod8`$ with

```math
p^{2m}\le P\le 2^{2m}p^{2m}.
```

This uses only the prime number theorem in a fixed arithmetic progression. Put $`V=(K^2)^m`$. Apply a uniform invertible linear transformation $`G`$ to the $`2m`$ base-$`p`$ digits of a word in $`[0,p^{2m})`$. In these transformed coordinates require each successive plane to belong to $`U_j(c)`$. The first three shifts are zero. For plane $`a+1`$ with $`3\le a<r`$, choose an independent uniform shift for each prefix of length $`a`$. Finally choose an independent vector of $`m-r`$ uniform shifts for each prefix of length $`r`$, used for all continuations of that prefix. A table means all the shifts, with no restrictions on their realized values. The final vector is called a trial when considering a particular possible choice before sampling.

The set in transformed coordinates has size at most $`(3p)^m`$. It meets a line in at most six points by the first nonconstant plane. This also holds within an $`r`$-prefix with a specified trial on the suffix. Two words from any two tables in the same coordinates have at most $`18^m`$ representations of each vector sum. If they have the same type, there is at least one. For different types the ordered plane labels together with the sum suffice for uniqueness. All these facts follow plane by plane, because shifts depend only on previous coordinates.

Write $`z`$ for the word before transformation, interpreted as an integer. In the mask include

```math
 z+\sum_{\nu=1}^{2m-1} e_\nu p^\nu+j'p^{2m}\pmod P,
 \qquad e_\nu\in\{-1,0\},\qquad -2\le j'\le 2^{2m}+2 .
```

To cover a target in $`[0,P)`$, represent its low $`2m`$ digits as a vector sum after applying $`G`$, then cancel each base-$`p`$ carry computed from the raw digit sums and adjust the final multiple of $`p^{2m}`$. These corrections can all go on one word. Thus any two tables of the same type cover the cyclic group. Independently translating the two masks preserves this. The size is $`O(\sqrt P)`$.

Choose one description per mask element. Include in its label the correction, the quotient removed upon reduction modulo $`P`$, the half of $`[0,P)`$ containing the result and the halves containing each raw digit (split $`[0,p)`$ into consecutive pieces of lengths $`\lceil p/2\rceil,\lfloor p/2\rfloor`$). Also include the plane labels of §1. The sum of two integers in specified halves is determined by its residue, since the range of possible sums has length strictly less than the modulus. Recover the ordinary sum of two mask values, undo the corrections and recover the raw digit sums in order. This determines the transformed vector sum. Hence for different types the labels give uniqueness as claimed. For any types, even without the labels, guessing just the bounded number of corrections, quotients and halves gives an $`O(1)`$ bound on cyclic sum counts. The log of the number of labels is $`O(\log P/\log\log P)`$. Arbitrary refinements preserve uniqueness.

## 3. Tests and carries

To test membership of $`v-y\bmod P`$ in a mask for a given $`y\in[0,P)`$, first remove one of the boundedly many corrections and allow a bounded multiple of $`P`$. In base $`p`$ the vector to test is then

```math
             G(z_0-\pi(y)) ,
```

where $`\pi`$ reads the low $`2m`$ digits and $`z_0`$ is fixed once the target, the adjustments and the borrow pattern are specified. There are $`O(1)`$ patterns per target. For upper bounds we may drop consistency conditions. Split $`[0,P)`$ at multiples of $`p^{2m}`$ if injectivity of $`\pi`$ is needed. All estimates on fibers below are uniform in translations and negation. In particular, changing the target does not change which input pairs have equal projections.

The same convention works for several binary intervals packed in one register, in order of increasing bit positions. Guess carries at the cuts between intervals. The packed difference is then an ordinary difference modulo $`P`$ with the offset adjusted by units at cuts. For example, if the intervals have sizes $`D,E`$ and the two raw sums are $`v_1+k_1D,v_2+k_2E`$, the packed sum is $`v_1+Dv_2+k_1D`$ modulo $`DE`$. One can split a packed register at a bounded number of extra cuts, with a bounded cost. Any cyclic shift in a packed register is handled by subtracting it from the offset.

## 4. Exposing the planes

Here is the probabilistic estimate we will use. A test is a finite collection of points with nonnegative weights in transformed coordinates. Points may have table indices, in which case the tables at different indices are independent, sharing $`G`$ and the first three planes. Test data must be fixed independently of the shifts being exposed. The mass of a prefix is the sum of weights over it. Write

```math
 b(0)=m,\quad b(3)=m-6,\quad b(a)=m-a-1-1/8\quad(4\le a<r).
```

At depth $`r`$ we bound only the mass in a specified prefix **passing a specified trial**, with $`b(r)=0`$.

Suppose that at depth 3 the mass per prefix, summed over all indices, is at most $`M p^{m-6}`$. The accepted mass through depth 3 is at most $`27M p^{m-3}`$. At depth $`3\le a<r`$ let the bound per index and prefix be $`B p^{b(a)}`$. Expose the next shifts. The mean of the new total conditional on previous decisions is at most $`3/p`$ times the preceding mass. Contributions from different (index, prefix) pairs are independent and bounded by $`B p^{b(a)}`$.

For independent variables in $`[0,b_*]`$ of total mean at most $`\mu`$, convexity of the exponential gives

```math
 \Pr(Z\ge z)\le (e\mu/z)^{z/b_*}\quad(z\ge\mu)
```

for their sum $`Z`$, with the zero cases interpreted directly. In particular $`Z\le e^2\mu+u b_*`$ except with probability at most $`e^{-u}`$. Divide the mass at each depth $`a`$ by $`p^{m-a}`$. With $`u=s^2`$ and $`\log p\asymp w`$, where $`w\gg s^{1/2}`$, the additive losses through depth $`r`$ are at most $`O(s^2 Bp^{-1/8})`$. The normalized mass at depth $`r`$ is therefore at most

```math
 C(M+s^2 Bp^{-1/8}). \tag{1}
```

All failures up to here have probability $`O(e^{-s^2})`$ per test. The final independent trial variables have total mean bounded by a constant times (1), by multiplying by $`(3/p)^{m-r}`$. The individual bound is the trial mass. We use the displayed tail again with that bound. This is a variant of the argument in [Astronage, §§3–4](https://hexagonmath.org/pdf/2612.00888v1#page=4).

## 5. One-register projection bounds

Suppose $`p^{2m}\asymp P`$, $`\log P\asymp w`$. Consider $`\exp(o(w))`$ fixed sets of size $`\le p^m\exp(o(w))`$ in the register, independent of $`G`$. With probability $`1-\exp(-\Omega(w))`$ in $`G`$, simultaneously for these sets and all translates as in §3, we have the following bounds after splitting at the indicated multiples.

* At depth 3 each prefix contains at most $`|D|p^{-6} + p^{m-7}`$ points of a set $`D`$.
* For $`4\le a<r`$ each prefix has at most $`C p^{b(a)}`$ points. At depth $`r`$ each trial mass is at most six.

For the first assertion use an unconditioned random linear map with independent uniform coefficients. The expected sum of squared deviations from $`|D|p^{-6}`$ is at most $`|D|`$, by counting pairs with the same image. Apply Markov and condition on invertibility, of probability bounded below. For the second, the expected number of ordered noncollinear triples projecting to a common $`a`$-prefix is at most $`|D|^3p^{-4a}`$ before conditioning. A fiber of size $`h>2p`$ contains at least $`h(h-1)(h-p)`$ such triples. The slack in the exponent is $`3b(a)-(3m-4a)=a-3-3/8>0`$. At $`r`$ there are no such triples with high probability, hence each fiber lies on a line. Translations preserve these conclusions.

Together with §4 this gives $`O(s^2)`$ hits per translated test for sets of size $`O(\sqrt P)`$, outside failures of probability $`O(e^{-s^2})`$ per test after the projection check. If $`|D|/\sqrt P\le e^{-\eta w}`$ for fixed $`\eta>0`$, the trial mean is exponentially small in $`w`$. For any fixed $`J`$ a constant bound on the hits suffices with failure probability $`\le e^{-Jw}`$ after the projection check. For a family of larger sets one may split them into pieces of size at most $`\sqrt P`$, provided only $`\exp(o(w))`$ distinct shapes up to translation are needed.
