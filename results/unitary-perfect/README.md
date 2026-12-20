# Unitary perfect numbers

**Vincent Zhu** · Research direction · Research note v2 · 20 December 2026

**The full size bound is proved in Lean.** Every unitary perfect number outside the five known examples exceeds $10^{100}$. The proof starts from the divisor sum. Hargrave’s reduction enters the separate repeated-prime results.

[Preprint](size100.pdf) · [LaTeX source](size100.tex) · [Lean proof](AstraLive/Solution.lean) · [Size theorem](SIZE.md)

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Two repeated squares in a unitary perfect number](R1.md) · [Repeated prime factors of a unitary perfect number](SIEVE.md) · [No sixth unitary perfect number up to $10^{100}$](SIZE.md)

Four results related to [Erdős problem 1052](https://www.erdosproblems.com/1052). The general finiteness question remains open.

1. **[The last family of two repeated squares](R1.md).** An exclusion for $K=5^2q^2$, $q>10^8$, where $K$ consists of the full repeated odd prime powers. Conditional on [Hargrave's version 6 reduction](https://zenodo.org/records/24734755), this gives exactly the five known numbers for $\Omega(K)\le4$. The new exclusion is a written proof with two exhaustive Python implementations. The no-return lemma and an estimate controlling all later primes have Lean proofs.
2. **[A sieve for repeated primes](SIEVE.md).** If there are $k>0$ distinct repeated odd primes, the least one is at most a fixed power of $\log(3k)$ times an absolute constant. There is also a bound counting only primes whose exponents are divisible by large powers of two. This written proof uses Hargrave's squarefree gap.
3. **[A partial split at exponent 18](#a-partial-split-at-exponent-18).** A separate finite certificate leaves only one unresolved prefix besides Wall's example.
4. **[A size bound](SIZE.md).** Lean proves both directions of the classification through $10^{100}$ and checks the completeness of the finite certificate. We believe the unrestricted cutoff first given in our December search is new. See the [dated comparison](../../PRIOR-WORK.md#the-size-bound-for-a-sixth-unitary-perfect-number) for scope and confidence.

## Reproduce the main result

For the size theorem, run `lake exe cache get` followed by `sh check-size.sh` here. The [verification guide](VERIFICATION.md) lists the three exported declarations.

For the two-square result and supplementary lemmas use the commands below. The Python scripts use the standard library (Python 3.9 or later). The Lean project pins Lean and Mathlib.

~~~sh
python3 r1.py
python3 contract.py
lake exe cache get
lake build Unitary
lake env leanexport Unitary -- Unitary.no_return Unitary.Tail.bound Unitary.reserve Unitary.Size.interval Unitary.Size.slack > unitary.export
lake env leanchecker --from-export unitary.export
~~~

The last two commands replay the five supplementary lemmas. The proof of completeness of the two-square searches remains a written argument.

## A partial split at exponent 18

If $2^{18}\parallel n$ and $n$ is unitary perfect, either $n=146361946186458562560000$ or its four smallest odd components, in order of their **values**, are $3,5,7,13$. This strengthens the condition on the surviving branch in the [December challenge](https://certxiv.org/abs/certxiv:2612.00052/open-challenge-disjoint-proof-tree-certificates-for-unitary-perfect-numbers-at). The challenge itself remains unresolved here. In particular the full seed factorization is $2^{18}+1=5\cdot13\cdot37\cdot109$.

Run the separate proof-tree check with

~~~sh
python3 verify.py
~~~

The input [split.json](split.json) records each split as an inclusive upper bound and the ordered list of pairs of a component and its child. A string denotes a leaf. The checker starts with the empty prefix and independently recomputes the remaining ratio and legal children.

For an increasing prefix of odd components $c_i$, put
$$
\frac ub=\frac{2^{19}\prod_i c_i}{(2^{18}+1)\prod_i(c_i+1)}
$$
in lowest terms and put $R=19-\sum_i v_2(c_i+1)$. Every completion needs $R\ge0$ and at most $R$ further components. The odd denominator $b$ must divide their product, so it cannot involve an assigned prime and cannot have more than $R$ distinct primes. These are the viability checks.

If anything remains then $u>b$. Every next component $c$ must satisfy
$$
\frac b{u-b}\le c\le\frac{Ru}{u-b}.
$$
The lower bound follows by considering its own ratio. For the upper bound, $(b/u)=\prod_j(1-1/(c_j+1))\ge1-R/(c+1)$ for the remaining components. The checker enumerates all odd prime powers in the permitted interval with unused prime base and checks viability again.

A gap leaf has an empty interval. For a shortfall leaf, let $m$ be the minimum possible next value given the previous component and the lower bound. For each $p^e\parallel b$, at least one component is a power of $p$ at least $\max(m,p^e)$. Replace it by the smallest such power and use $m$ for each of the remaining slots. This overestimates the achievable ratio. A shortfall means even this bound is too small. These are prefix arguments in the spirit of [Maciejewski's search](https://certxiv.org/abs/certxiv:2611.00005).

The certificate replay verified 624 splits, 1,789 shortfalls, 446 gaps, Wall's exact equality and one unresolved prefix. At that prefix the remaining ratio is $4096/4033$ with $12$ units of 2-adic valuation left. The script explicitly checks this exception.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
