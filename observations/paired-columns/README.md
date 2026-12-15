# Complementary columns in a six-by-six magic square

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#paired-columns) · [Study index](../../VERIFY.md#december-15-studies)

We exclude one family in [Boyer’s additive and multiplicative square problem, 6a](https://plus.maths.org/comment/8496). The unrestricted question remains open here.

## Construction under test

Seek a $6$ by $6$ array of distinct positive rationals whose rows
and columns have common sum $S$ and common product $P$. The original
also requires the two long diagonals. Suppose there is a **fixed**
partition of the columns into three pairs such that across every
row the two entries in each pair sum to $T=S/3$. Divide all entries
by $T$. Suppose each normalized entry is a rational with no prime
above 19 in its reduced numerator or denominator. There is no
height bound.

In the normalized array the common sum is 3 and the common product
is $R=P/T^6$. The 18 complementary pairs have 18 distinct labels,
each a pair of coprime positive integers $a<b$ for entries
$a/(a+b), b/(a+b)$. Each of $a,b,a+b$ is 19-smooth. The case $a=b$
is excluded. Distinct labels do not share entries.

Write a support for the six labels occurring in a column. A column
and its mate give six oriented fractions $y_i$ with
$$
\sum y_i=3,\qquad \prod y_i=\prod(1-y_i)=R.
$$
The three column pairs thus require three disjoint supports at the
same product. Moreover each row chooses one label from each of these
supports with product of the three norms $x(1-x)$ equal to $R$,
where $x=a/(a+b)$ for that label. Six such triples are necessary.
This test does not require diagonal constraints.

For any height or prime set, two qualifying oriented columns with
the same $R$ and three common entries are identical as sets.
Indeed subtract the monic polynomials with these two lists of roots.
The difference has degree at most four since the sums agree. It
vanishes at 0 and 1 by the two products and at the three common
entries. Thus even on one support there is at most one orientation
up to complement, since one can always ensure three agreements by
complementing the second column if necessary.

## Exhaustive computation

By [von Känel and Matschke, Theorem A](https://arxiv.org/pdf/1605.06079#page=7)
there are 3,649 solutions of the unit equation up to symmetry for
the first eight primes. Each orbit has just one representative
$0<x\le1/2$ with both summands positive in ascending order. The
[authors' data](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/s-unit-equation/solutions_2_3_5_7_11_13_17_19.txt)
supply the triples. Check the cardinality, coprimality, distinctness,
ordering and prime factors, then discard $(1,1,2)$. Completeness
uses the cited theorem, whose computation was not independently replayed.

Set $u=(b-a)/(b+a)$ and encode $y=(1+\sigma u)/2$ by sign
$\sigma\in\{-1,1\}$. The conditions imply
$$
\sum \sigma u=0,\qquad \prod(b/a)^\sigma=1 .
$$
It is impossible to have only one positive sign. Its $u$ would be
the sum of five others, but $\operatorname{arctanh}$ is strictly
superadditive on positives with sum less than one, by its power
series. The product condition forces the same equality after applying
$\operatorname{arctanh}$ termwise. Reversing all signs preserves the
conditions, so consider three against three and four against two.

Let $D$ be the lcm of all denominators $a+b$. Let $H$ be the dot
product of the prime exponent vector with fixed integer weights.
The key
$$
h=712917499 D u+H(b)-H(a)\pmod {2^{64}}
$$
must have signed sum zero. The filter is deterministic. A collision
can only add work. In the first case compare every unordered triple
sum with all earlier triple sums. In the second compare the sum
of the first three positive keys with the sum of the two negative
keys minus the greatest-indexed positive key. Require distinct indices
and the prescribed ordering of that last index.

The [C++ search](pairs6.cpp) sorts pair sums once and enumerates
triple sums one bucket at a time, translating half-open intervals
with unsigned wraparound. Linear probing visits every equal key
before an empty slot. The final counters check that all 8,084,552,896
positive triples and all 24,253,658,688 pair-minus-one candidates
were visited. The [Python check](pairs6.py) uses exact fractions to
test hits, grouping them by product and then unordered support.
The extra multiplicative hash on output affects only sorting.

## Result

The search returned 94,465 hits. Exact testing left 94,460 supports.
There were 92,779 products with one support, 810 with two, 19 with
three and one with four. The four-support product was
$14101857/3089157760$. There were just six choices of three
pairwise disjoint supports with the same product. Among the
$6\cdot6^3=1296$ possible single rows in these six choices,
**none** had the required product. A second calculation by direct
integer multiplication and cross multiplication on the hit file
agreed. An earlier run with a different key retained only groups
of at least four hits and recovered the same four-support product.
That shortcut alone only works with additional symmetry such as
vertical reflection, when the diagonals provide another support.

This excludes the construction under test even without diagonals.
The result also applies after transposition. Neither a fixed pairing
nor the smoothness assumption follows from the original rules.
Look outside this family. A complementary pairing varying from row
to row need not give complementary columns.

For reproduction save the linked table as sol19.txt. The SHA256
of the copy used was
`e0a3e69866745312a6f891795156a197dabfc6abed3861a620d73cd3f89e9212`.
Use C++17 and Python 3.9 or later on Linux with assertions enabled. Run from this directory. The output prefix belongs in a new temporary directory. Only use a checker you have compiled yourself.

~~~sh
work=$(mktemp -d)
g++ -O3 -std=c++17 pairs6.cpp -o "$work/search"
python3 -B pairs6.py sol19.txt "$work/hits" "$work/search"
~~~

The first search took about 927 seconds on one thread. For this release we compiled the same source, regenerated the valuation keys and repeated the exact tests on the saved hits, without repeating the full enumeration. The conclusion depends on the completeness of the cited input table and the enumeration. It has no Lean verification.
