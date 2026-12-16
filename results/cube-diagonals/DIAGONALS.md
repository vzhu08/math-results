# A search using both diagonals

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Project](README.md) · [Prior work](../../PRIOR-WORK.md#two-cube-square-exclusions) · [Checker](diagonals.cpp)

The lead checked the search logic and ran the enumeration twice with the same algorithm.

AI designed and implemented the search for
[Boyer's small enigma 4b](https://plus.maths.org/comment/8496).

**Finite result.** No square satisfying all fourteen conditions can
use 36 distinct positive integer cubes whose roots are all at most 48.
There is no symmetry assumption. Larger roots remain open here.

## Cutting the array into three parts

If all roots are at most $N$, the magic sum is between
$\lceil\sum_{i=1}^{36}i^3/6\rceil$ and
$\lfloor\sum_{i=N-35}^{N}i^3/6\rfloor$, since six times the sum
is the total of the 36 cubes. Group all six-element subsets of the
root range by cube sum, keeping only this interval. All fourteen lines
must be distinct six-element sets.

For each sum try two disjoint sets $D,E$ as the diagonals. It is
enough to try each unordered pair since reflecting the square
exchanges the diagonals. Each row and column must meet each diagonal
once. For $a\in D,c\in E$, store the four remaining roots of every
such line at the pair $(a,c)$. The union of all eligible lines must
contain at least 36 roots and include all of $D,E$.

Take opposite indices $i$ and $7-i$. Write $a,b$ for the two main
diagonal roots at these rows, $c,f$ for the other diagonal roots in
the same order. Then the two rows use pairs $(a,c),(b,f)$ and
the two columns use $(a,f),(b,c)$. Their four remaining sets of
four roots must be pairwise disjoint since all four intersections
of the rows with the columns are already on the diagonals.

Repeat on the remaining diagonal roots. One may fix $a$ to be the
least remaining main diagonal root at each step. This simply chooses
which opposite indices to process next and which one to name first.
The other main diagonal root and the ordered pair on the other
diagonal are unrestricted. Between two different groups, the
four-element sets of any two rows, or any two columns, are disjoint.
Each row set meets each column set from another group exactly once,
away from the diagonals. These are necessary tests. Any genuine
square therefore reaches depth three in the search.

## Replay

Run `c++ -std=c++17 -O3 diagonals.cpp -o diagonals` with GCC or
Clang and `./diagonals 48`. On compatible x86 processors
`-mpopcnt` speeds up population counts. The code uses one bit per
root, with bit zero standing for 1. Counts are for the stated bound.

The range of line sums is 73,926 through 229,482. It contains
8,436,016 six-element sets. After skipping groups with fewer than
fourteen sets or fewer than 36 roots in their union, there are
119,065,774 unordered disjoint diagonal pairs. For each such pair
the program tests the partners as above. The counts of surviving
partial choices at depths one, two and three are respectively
20,981,042, 50 and **zero**. These are search counts including
different choices of ordered partners, without any assertion of
inequivalence under symmetries.

This is an exhaustive finite computation, without Lean verification.
It does not decide existence over all positive integer roots.
