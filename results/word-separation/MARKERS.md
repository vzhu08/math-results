# Two prime divisors and arbitrary marked blocks

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#fixed-markers) · [Study index](../../VERIFY.md#december-15-studies)

Fix a positive integer $m$ with at most
two distinct prime divisors and a finite alphabet with a distinguished
letter #. The primitive words containing exactly $m$ occurrences of #
form a context-free language (CFL). The intervening strings are arbitrary,
possibly empty. This also gives a positive answer for the binary regular
slice $R_6=(a(ab^+)^+)^6$. The construction depends on $m$. It does
not settle [Shallit 7](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=29).

## Prior comparison

The [1997 paper](https://publi.math.unideb.hu/paper/376/download/10_5486_PMD_1997_1707.pdf#page=6)
uses scalar exponents in $(ab^*)^n$. Its Theorem 1 is for three
prime powers and its introduction cites the two-prime case.
[The R6 report, §§1–3](https://github.com/ajax711/Primitive-words-problem-/blob/a43501c831cb0a2a6ae061bdfeb4c11493cd3a72/infinite-ambiguity/claude_round4-5_2026-11-18/reports/r6.md)
supplies the nested tests and equal-length proof. The
[accompanying audit, §4](https://github.com/ajax711/Primitive-words-problem-/blob/a43501c831cb0a2a6ae061bdfeb4c11493cd3a72/infinite-ambiguity/claude_round4-5_2026-11-18/reports/audit4.md)
left the general cover and scalar citation unresolved. Here we change
the scalar test to total block length, supply its proof and handle
unequal lengths by propagation. This bypasses the particular cover
conjecture with just the two separate letter counts. No priority claim.

## Reduction

Rotate to start at # and write the $m$ blocks as # followed by strings.
For a prime $r\mid m$, the word is an $r$th power precisely when shift
by $m/r$ blocks fixes the list. A root must itself start at a marker
and contain $m/r$ markers. Every proper power is a prime power in the
sense of being an $r$th power for some prime $r$. CFLs are closed
under cyclic shift, and primitivity is invariant under rotation.

For $m=1$ the whole slice works. For one prime it suffices to exhibit
two unequal blocks at the required separation. A pushdown automaton
can guess a mismatch and compare its offset from the start in the
two blocks, allowing an end marker as a mismatch.

Otherwise let $p<q$ be the two primes. Group $m/(pq)$ consecutive
blocks into each of $pq$ strings $z_k$, retaining the internal markers.
These boundaries are regular since $m$ is fixed. Work modulo $pq$.
Both shifts $q$ and $p$ must fail. View the strings as $p$ rows of
$q$ entries, going down a row index by adding $q$ and along a row
by adding $p$. This is a grid by coprimality. The target is exactly
the existence of two consecutive rows

$$ A_i=z_{s+ip},\qquad B_i=z_{s+q+ip},\qquad i\in\mathbb Z/q $$

which differ somewhere and for which the list of pairs $(A_i,B_i)$
is nonconstant. Indeed choose a nonconstant row and follow consecutive
rows until the first change. Only finitely many choices of $s$ arise.

## Certificates

Write $a_i=|A_i|,\ b_i=|B_i|$. Each test implies both required defects.

1. $a_i-b_i\ne a_{i+1}-b_{i+1}$. This is one signed counter.
2. $|a_i-b_{i+1}|\ne |b_i-a_{i+1}|$. The cyclic order of the
   four blocks is $A_i,A_{i+1},B_i,B_{i+1}$, since $p<q$ and
   $p+q<pq$. Thus the two pairs are noncrossing. Rotate and name
   them $X,Y,Z,T$ in cyclic order, with the larger difference on
   $X,T$. We can handle either orientation by reversal. To check
   $|X|>|T|+\big||Y|-|Z|\big|$, push $X$, pop on a guessed
   prefix of $Y$, match the remainder of $Y$ to a prefix of $Z$
   using a separate stack symbol, pop the surplus of $Z$, then pop
   $T$ and require something left. The least possible total surplus
   of $Y,Z$ is their absolute length difference. Both stack top
   types and all intervening untested blocks are handled in finite
   control. Rotation of marked positions is legitimate by cyclic
   closure with regular marking and erasure.
3. Put $P(X,Y),S(X,Y)$ for common prefix and suffix lengths.
   For $(X_i,Y_i)=(A_i,B_i)$ or $(B_i,A_i)$, accept if
   $$
   P(X_i,Y_i)+S(X_i,X_{i+1})<|X_i|\quad\text{or}\quad
   S(X_i,Y_i)+P(X_i,X_{i-1})<|X_i|.
   $$
   In the first test, read cyclically from $Y_i$ through $X_i$
   to $X_{i+1}$. This order holds for either row because $p$
   is less than both $q$ and $pq-q$. Compare a mismatch aligned
   from the start of $Y_i,X_i$ and then another aligned from the
   ends of $X_i,X_{i+1}$. The counted prefix and suffix in
   $X_i$ are disjoint. Their mismatch letters may coincide at a
   single position. A shorter partner can end in place of its
   mismatch letter. Guessing any such offsets suffices, since the
   first mismatch minimizes each. The second test follows by
   reversing the reading order and the strings. These two sequential
   stack comparisons are precisely the nested construction cited above.

## Completeness

Suppose both defects are present but all tests fail. By the first two
tests $a_i-b_i=D$ is constant and $4D(b_i-b_{i+1})=0$, by squaring.
Put $P_i=P(A_i,B_i)$ and $S_i=S(A_i,B_i)$. Failure of test 3 says
that for each row $X$, the suffix of $X_i$ after its first $P_i$
letters is a suffix of $X_{i+1}$. Also its prefix before the last
$S_i$ letters is a prefix of $X_{i-1}$.

* If $D=0$, take any column with a mismatch. Its first differing
  letter is copied into the next column at the same distance from
  the end in both rows. Hence $a_{i+1}-P_{i+1}\ge a_i-P_i>0$
  around the cycle. Equality holds everywhere. Likewise $a_i-S_i$
  is constant and positive by backward propagation. All columns
  share, within each row, the same suffix spanning the first
  difference through the end, and the same prefix through the last
  difference. The first difference in this common prefix is at a
  fixed position. Thus $P_i$, and hence $a_i$, are constant. The
  two shared pieces cover the entire string, contradicting variation.
* Otherwise interchange rows to get $a_i=a>b=b_i$. If $P_i<b$,
  both differing letters are copied into column $i+1$ at index
  $P_i$ because each row has constant length. Thus $P_{i+1}\le P_i$,
  also true if $P_i=b$. Dually $S_{i-1}\le S_i$. Both quantities
  are constant, say $P,S$. The $A_i$ agree at zero-based positions
  $k<a-S$ or $k\ge P$. In the remaining interval
  $a-S\le k<P$, the common prefix and suffix within column $i$ give
  $A_i[k]=B_i[k-D]=A_i[k-D]$, with $0\le k-D<k$. Induction gives
  agreement everywhere. The $B_i$ agree before $P$ by the within-column
  prefix and from $P$ onwards by propagation. Again the pairs are constant.

This proves completeness. For $R_6$ the six cyclic occurrences of
$aa$ uniquely mark the six blocks. A root repeats those markers.
Apply the six-block result by inserting # at the start of every
marked block, intersecting with the regular marked pattern and erasing #.
Equivalently this argument works with any fixed number of such blocks
having at most two prime divisors.

## Checks

Run `python -B markers.py`. The two-row equivalence
held on 117,649 triples of binary pairs of strings of lengths 0 to 2
and 24,000 seeded tests on longer rows and both periodic length patterns.
These tests check the logical cases only. The automaton construction is
a written proof. The construction has no Lean certificate. The missing step
for the prize includes handling an unbounded number of markers without
assuming a fixed list of root exponents.
