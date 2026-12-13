# Powers of two among adjacent products

**Vincent Zhu** (research direction) and **OpenAI Codex** (proof and code)

13 December 2026 · Version 1

### The last entry is $`n`$

[Zhi-Wei Sun, Conjecture 4.8(ii)](https://link.springer.com/content/pdf/10.1007/s10801-021-01028-8.pdf#page=17) asks for exactly one power of two among the sums of adjacent products of permutations of $`1,\ldots,n`$ ending in $`n`$, for each $`n>4`$. Different permutations may realize the same value.

**Result.** At most one such power exists for every $`n\ge2`$. There is exactly one for all sufficiently large $`n`$, and for $`5\le n\le 2^{1000000}`$. The argument does not exclude a finite set of exceptions above this explicit range.

Let $`A=(n^3-n)/6`$, $`m=\lfloor n/2\rfloor`$ and let $`T`$ be the least power of two strictly greater than $`A`$. The [bounds](README.md) give $`A+m\le F\le 2A`$, so only $`T`$ can occur. For $`n\ge9`$, the spectrum gives the exact failure criterion

```math
T<A+m\quad\text{or}\quad T\in\{2A-2,\,2A-4\}.
```


The two other holes are odd. In fact $`T=2A-2`$ is impossible, since then $`3T=(n-2)((n+1)^2+2)`$. The second factor has 2-adic valuation at most one and odd part greater than 3.

**Arithmetic reduction.** For $`n\ge12`$, failure forces

```math
|n^3-3\cdot 2^e|\le 2n
```


for some nonnegative integer $`e`$. Use $`3\cdot 2^e=6T`$ at the lower end, since $`n^3-n<6T<n^3-n+6m`$. At the upper end use $`3T=n^3-n-12`$. Write $`e=3k+r`$ with $`0\le r\le2`$, $`\alpha=(3\cdot2^r)^{1/3}`$ and $`b=2^k\alpha`$. Then

```math
|n-b|\le\frac{2n}{n^2+nb+b^2}<1/b<2^{-k},\qquad
|\alpha-n/2^k|<2^{-2k}.
```


Here $`k\ge3`$, since $`k\le2`$ gives $`b\le4\sqrt[3]{12}<10`$. Each $`\alpha`$ is an irrational algebraic number. [Ridout's theorem](https://doi.org/10.1112/S0025579300001182), for example in the form [Bugeaud (2.2)](https://www.numdam.org/item/10.5802/jtnb.749.pdf#page=4) with base 2, $`s=t=1`$ and exponent $`1+1/2`$, allows only finitely many such pairs $`(n,k)`$. This proves the eventual assertion. No numerical bound for the last exception is used.

**Explicit range.** Let $`K=1000000`$. If $`n\le 2^K`$, the inequality forces $`k\le K`$. The fractional part of $`2^k\alpha`$ would be within $`2^{-k}`$ of 0 or 1. Hence fractional bits $`k+1`$ through $`2k`$ of $`\alpha`$ would be constant, with bit positions starting at one.

[check.py](check.py) obtains the first $`2K`$ fractional bits by computing an integer $`z`$ and checking

```math
z^3<(3\cdot2^r)2^{6K}<(z+1)^3.
```


Thus $`z=\lfloor2^{2K}\alpha\rfloor`$ regardless of how the candidate was generated. The longest constant runs for radicands 3, 6 and 12 have lengths 21, 24 and 24 respectively. For each radicand the script also checks each required block with $`3\le k`$ up to that longest run. All contain both digits. The same script checks the small cases separately by exact subset enumeration.

### What changes with a different final entry?

Three consequences illustrate the dependence on the endpoint.

1. **An unconditional variant.** For every $`n\ge5`$ there is a permutation ending in $`n-2`$ with a power-of-two score. For $`n\ge9`$ its lower and upper limits are $`A+m+1`$ and $`2A+2n-5`$. The upper limit is at least twice the lower, and the only missing score is odd. The small orders are checked in the script. This assertion is existence only.
2. **A common power on a growing interval of endpoints.** Fix $`0<\delta<1`$. For all sufficiently large $`n`$ and every $`n-n^{1-\delta}\le j\le n`$, exactly one power occurs, the same $`T`$ for all these $`j`$. In this range $`L-A`$ and $`U-2A`$ are $`O(n^{2-\delta})`$. Failure of $`T`$ or occurrence of $`2T`$ would force $`T`$ within $`O(n^{2-\delta})`$ of $`A`$ or $`2A`$, including the bounded gaps. All other powers are outside the range. With $`6T`$ or $`3T`$ as before this gives $`|\alpha-n/2^k|=O(2^{-(1+\delta)k})`$, since $`2^k`$ is comparable to $`n`$. Apply the same theorem with exponent $`1+\delta/2`$.
3. **All endpoints at once.** For all but $`O(\log X)`$ orders $`5\le n\le X`$, every $`j`$ gives exactly the same single power $`T`$. The preceding argument with the crude bound $`O(n^2)`$ shows any exceptional order has $`|n-(3\cdot2^e)^{1/3}|=O(1)`$ for some $`e=O(\log X)`$.

### A uniform proportion without Diophantine approximation

Even at exceptional orders, at least $`(1/\sqrt2-o(1))n`$ choices of $`j`$ give exactly one power as $`n\to\infty`$. Put $`t=2(T-A)/n^2`$. Only $`T`$ and $`2T`$ need to be considered for large $`n`$, since $`U<4A`$. Uniformly for $`x=j/n`$,

```math
2(L-A)/n^2=(1-x)^2+O(1/n),\qquad 2(U-2A)/n^2=1-x^2+O(1/n).
```


Here $`T\le2A\le U`$ and $`2T>2A>L`$. Ignore the at most five endpoint choices with holes. Up to $`O(\sqrt n)`$ choices of $`j`$, the two eligibility sets in $`x`$ are the terminal interval of length $`a=\min(1,\sqrt t)`$ and the initial interval of length $`b=\sqrt{\max(0,1-2t)}`$, respectively. The error follows by taking square roots of perturbed thresholds, clipped to $`[0,1]`$.

Exactly one power corresponds to the symmetric difference, of length $`\min(a+b,2-a-b)`$. On $`0\le t\le1/2`$ concavity gives $`a+b\ge1/\sqrt2`$ and Cauchy–Schwarz gives $`a+b\le\sqrt{3/2}`$. For larger $`t`$ the sum lies in $`[1/\sqrt2,1]`$. This proves the claim with an additive $`O(\sqrt n)`$ error.
