# Opposite roots in an arithmetic progression

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Project](README.md) · [Prior work](../../PRIOR-WORK.md#two-cube-square-exclusions) · [Checker](center.cpp)

Two separate AI sessions reviewed the reduction and checker. One independently repeated the smaller run at 120. The lead performed the full run.

AI developed the reduction and checker for [Boyer's small enigma 4b](https://plus.maths.org/comment/8496).
The problem asks for a magic square of order six with distinct positive
cubes. We impose a symmetry on the **roots** and require only the twelve
row and column sums. The unrestricted problem remains open here.

**Result.** There is no such semimagic square with 36 distinct positive
rational roots satisfying both of the following conditions.

* Root pairs in cells exchanged by a half turn have a common sum.
* The roots lie in an arithmetic progression of at most 402 terms.

The offset and step of the progression are unrestricted. The result
allows arbitrary row and column permutations before testing the symmetry.
In particular the roots in any such symmetric example with integer roots
would have to span at least 402 times the gcd of their differences.
The proof combines elementary arguments with a finite search.

## The parity obstruction

First consider an array of order $2n$ with $n$ odd. Suppose opposite
roots average to a common positive rational center, and their
signed deviations are all nonzero and have the same
two-adic valuation. Then **no** common positive integer power of
the roots gives equal row and column sums.

Indeed rescale the deviations to odd integers $t$ by a common rational
factor and apply the same scaling to the center, writing it as $p/q$
in lowest terms. For exponent $k\ge1$ put
$$
 G(t)=(p+qt)^k-(p-qt)^k .
$$
This odd function of $t$ sums to zero on each line by subtraction of
the opposite line. The top half of the array and its left half each
sum to zero under $G$. Adding leaves twice the sum in the top left
quadrant, by cancellation of the other two quadrants.

But this quadrant has $n^2$ terms, all with the same valuation.
If $p,q$ are odd, exactly one base is 2 modulo four and the other
is divisible by four, giving valuation $k$. Otherwise the bases are
odd. An odd exponent gives $v_2(G)=1+v_2(q)$ by factoring the
difference. For $k=2^a b$ with $a\ge1$ and $b$ odd, the first
difference and sum of the $b$-th powers have valuations $1+v_2(q)$
and $1+v_2(p)$ by the same factorization. Each subsequent sum of
even powers gives one more factor of two. This again is independent
of $t$. An odd number of such terms cannot sum to zero.

This is a variant of the classical parity obstruction for natural
associated squares. Compare [Theorem 8 on type A squares](https://citeseerx.ist.psu.edu/document?doi=bf3bec0df01083f7b81867e17e54a770f3245957&repid=rep1&type=pdf#page=20).
Here it is the difference of two powers that has a common valuation.

For our order-six problem, measure roots in units of the positive
step of the progression. Both step and offset are rational since two
distinct rational roots occur. The minimum and maximum roots are
opposite partners. Their indices differ by at most 401. If this
difference is odd, the doubled deviations are all odd, excluded
above. Otherwise the deviations are integers of magnitude at most
$H=200$. None is zero, since opposite cells are distinct.

## A finite list even with unbounded offsets

The scaled roots are $M+t$, with $M=p/q>0$ in lowest terms.
Each absolute deviation occurs exactly twice, at opposite cells.
The 18 magnitudes are distinct, so $M>18$ by positivity.
For a row or column let $U=\sum t$ and $V=\sum t^3$.
Subtract the sum of cubes on its opposite line and then add the
two line sums. We obtain
$$
 3p^2U+q^2V=0,\qquad \sum t^2=P                         \tag{1}
$$
where $P$ is the same on all lines, since $M>0$.

If $U=0$ on every line, also $V=0$ on every line. We can check
all those lines together by using $M=H^2$ in (1). Indeed $|V|\le6H^3$
does not allow nonzero $U$ at this auxiliary value.

Otherwise take a line with $U\ne0$ and put
$b=\min(H,\lfloor(p-1)/q\rfloor)$. Since $t^3\equiv t\bmod6$,
$$
 r=\frac{6q^2}{\gcd(3p^2+q^2,6q^2)}\quad\text{divides }U.
$$
Also $q^2$ divides $3U$ by coprimality. The elementary bound
$|4t^3-3b^2t|\le b^3$ for $|t|\le b$ follows by checking the
endpoints and the critical points $\pm b/2$. Sum it on the line:
$$
 (12p^2+3b^2 q^2)|U|\le6b^3 q^2.
$$
As $p/q>b$ and $q^2\le3|U|$, it follows that
$$
 5q^2\le6H,\qquad 2p^2\le3H^3,\qquad
 (12p^2+3b^2 q^2)r\le6b^3 q^2.                         \tag{2}
$$
These are the finite loop bounds and the filter in the checker.

## Six lines that must survive together

For each center, list each possible signed line up to permutation and
overall sign, using (1) and the bound on the magnitudes. Separate the
list by $P$. Within each group join two lines if their magnitude sets
meet in exactly two places, with signs agreeing at one and disagreeing
at the other. This is independent of the two choices of overall sign.

The first three rows and the first three columns must be six distinct
vertices. No two of these rows share a magnitude, and likewise for
columns. Row $i$ and column $j$ share the signed deviation at $(i,j)$.
They also share the magnitude at $(i,7-j)$, since its opposite
$(7-i,j)$ belongs to column $j$ with opposite sign, using indices
from one. Those are their only two common magnitudes. We thus need
all nine edges of a complete bipartite graph with three vertices on
each side. Deleting every vertex of current degree below three, until
none qualify, cannot remove a vertex of this graph.

For clarity, put $f(t)=3p^2t+q^2t^3$. We must find signed sums of
six distinct magnitudes under $f$ equal to zero. Orient a line to
have at least three positive terms. When there are three of each
sign, match equal sums of positive triples, querying a table before
inserting the current triple. Otherwise keep the three largest
positive terms on the left. The right side is then a signed triple
on magnitudes $a<b<c$ with one or two minus signs and positive sum.
With one minus sign, any of the three locations is possible. With
two, the positive term must be at $c$ by strict increase of $f$.
These are exactly the remaining queries. The negative right-hand
terms must be smaller in magnitude than all three left-hand terms.
Every match is checked for disjointness. The hash table uses chains
and exact integer keys.

## Replay

Run the following in this directory with a C++17 compiler and the
usual 32-bit `int` and 64-bit `int64_t` types.

```sh
c++ -std=c++17 -O3 center.cpp -o center
./center 200
```

For $H\le200$, the bounds in (2) give $p^2\le12000000$ and
$q^2\le240$ in the finite search. The auxiliary center has
$p\le40000,q=1$. The integer keys and tests fit in signed 64 bits.
The bucket multiplication uses unsigned wraparound. The table has
at most $\binom{200}3$ records per center. An explicit size check guards the group indices before conversion
to 32 bits.

For the cumulative edge count, the possible degree of a signed line is
at most $15\cdot4\binom{194}2/6=187210$. Choose its two shared
magnitudes. Up to global sign, the neighboring line's signs there are
fixed by the required agreement and disagreement. Choose two more
signed entries on magnitudes outside the original six. The two remaining
entries $x,y$ have given $K=x^2+y^2$ and given
$$
 f(x)+f(y)=(3p^2+3q^2K/2)s-q^2s^3/2,\qquad s=x+y.
$$
This function is strictly increasing on $s^2\le2K$, since $K\le2b^2$
and $p/q>b$. Thus the unordered remaining pair is determined. Each
neighbor was counted six times. There are at most $3464\cdot15+1$
centers including the auxiliary one, with at most $10^9$ lines each
by the size guard. Dividing the resulting degree sum by two gives an
edge bound below $4.87\cdot10^{18}$.

| Search | Centers | Lines | Groups of size at least six | Edges | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Auxiliary | 1 | 32,147 | 836 | 327 | 0 |
| Finite list | 2,449 | 75,750,911 | 1,879,810 | 717,697 | 0 |

The totals count repeated lines again at each center. Group and
edge counts omit groups of fewer than six lines. The absence of
surviving vertices proves the stated exclusion. No Lean verification
is claimed. This method alone gives neither a bound on the progression
length in general nor a reason that opposite roots have a common sum.
