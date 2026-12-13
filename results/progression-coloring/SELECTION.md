# Detecting changes using different tests on the two words

**Vincent Zhu (research direction) and OpenAI Codex (construction and proof)** · 13 December 2026

The following variant of the [two-list argument of Cinna Davis and GPT-6.2 Astra, §1](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/coloring.md) will be used for progression colorings. Each word chooses a test. Two words may choose different tests, and agreement is only required approximately on the selected coordinates. The cost depends logarithmically on the number of available tests.

## Lemma

Fix $`C>0`$ and let $`m`$ be sufficiently large. Let $`\mathcal X`$ be a family of at most $`\exp(Cm\log m)`$ objects and let $`S`$ be a set of at most $`m^C`$ tests. For each $`X\in\mathcal X`$ and $`s\in S`$ give a vector

```math
 F_s(X)\in[0,1]^m,\qquad g_s(X)=m^{-1}\sum_i F_s(X)_i .
```

Each object designates one test $`s_X`$. Let $`m^{-C}\le\delta\le1/4`$. There are sets $`T(X)\subseteq[m]`$ with

```math
 |T(X)|\ll_C \delta^{-1}\sqrt{m\log m}
```

such that if $`g_s(Y)-g_s(X)\ge\delta`$ for **both** $`s\in\{s_X,s_Y\}`$, then for some $`i\in T(X)\cup T(Y)`$ and some $`s\in\{s_X,s_Y\}`$,

```math
                  |F_s(Y)_i-F_s(X)_i|>\delta/8.
```

One may take $`T(X)`$ to depend only on the data of $`X`$ (its matrix of scores and its designated test) and the fixed family, with identical data receiving identical sets.

## Proof

Identify identical data. Use lists of $`\ell=\lceil K\sqrt{m\log m}/\delta\rceil`$ independent samples $`(i,t)`$, uniform in $`[m]\times[0,1]`$. Here $`K`$ is a large constant depending on $`C`$. Keep distinct list indices even for repeated entries. There are left and right families. Their keys are $`(s,a)`$, where $`s\in S`$ and $`a`$ is an integer multiple of $`\delta/8`$ between 0 and $`1-\delta/2`$. In each family with this key draw

```math
           \left\lceil (1-a)^{-\ell} e^{\delta\ell/8}\right\rceil
```

lists independently. Use all keys on both sides. The left cost at $`X`$ for test $`s`$ is $`g_s(X)`$ and the right cost is $`1-g_s(X)`$.

A left list is available at $`X`$ when $`t>F_s(X)_i`$ throughout it. For right lists require $`t\le F_s(X)_i`$. Thus, on either side, if the cost at $`X`$ is at most $`a`$, the expected available count at that key is at least $`e^{\delta\ell/8}`$. Except with probability at most $`\exp(-e^{\delta\ell/8}/8)`$ it is at least half as large by the binomial lower tail.

Call a list bad at $`X`$ if its cost there is at least $`a+\delta/2`$ and every test along its list passes the **relaxed** inequality. These inequalities are $`t>F_s(X)_i-\delta/8`$ on the left and $`t\le F_s(X)_i+\delta/8`$ on the right. The expected bad count at a key on one side is at most

```math
     2e^{\delta\ell/8}
         \left(\frac{1-a-3\delta/8}{1-a}\right)^\ell
          \le 2e^{-\delta\ell/4}.
```

Indeed, relaxing the inequality raises the probability of success per entry by at most $`\delta/8`$.

There are only polynomially many keys, so the total bad count at $`X`$ over both sides has mean at most $`e^{-\delta\ell/5}`$ for large $`m`$. Set

```math
                   k=\left\lceil 10(C+1)m\log m/(\delta\ell)\right\rceil .
```

The probability of $`k`$ or more bad indices is at most $`e^{-k\delta\ell/5}`$ by independence and summing over sets of $`k`$ indices. A union bound over all objects and keys fixes the lists with the availability conclusions and fewer than $`k`$ bad indices everywhere.

Independently orient each edge between a left index and a right index with probability $`1/2`$ in either direction. At every object and every key where the cost is at most $`a`$, seek an available list whose index points to all opposite bad indices at that object, **including those from other keys**. For any one request each available index succeeds with probability at least $`2^{-k}`$, independently across candidates. The probability of no such index is at most

```math
        \exp\!\left(-2^{-k}e^{\delta\ell/8}/2\right).
```

For large enough $`K`$ we have $`k\log 2<\delta\ell/16`$. Another union bound fixes one orientation satisfying all requests.

Use only $`s_X`$ at $`X`$. On each side round the cost up to a multiple $`a`$ of $`\delta/8`$ and take one successful list at this key if $`a\le1-\delta/2`$. Include its positions in $`T(X)`$. Thus $`|T(X)|\le 2\ell`$.

Suppose the two gaps of the lemma hold. The left cost of $`X`$ at $`s_X`$ and the right cost of $`Y`$ at $`s_Y`$ are at most $`1-\delta`$, so both selected lists exist. At the other object the corresponding costs are at least $`a+\delta/2`$ even after rounding. If all indicated score differences were at most $`\delta/8`$, the chosen left list for $`X`$ would be bad at $`Y`$ and the chosen right list for $`Y`$ bad at $`X`$. The edge between them would point in both directions. This proves the lemma.
