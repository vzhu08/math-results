# Middle levels in blocks of equal length

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

## Result

**Proposed solution to P24, ordinary version.** We believe the combined
signature and block rule giving this short implementation is new.
See the [dated comparison](../../PRIOR-WORK.md#middle-levels-in-equal-blocks).

For every $n\ge1$, set $m=2n+1$. There is a cyclic listing of the $m$-bit
words of weight $n$ or $n+1$ with these two interfaces to **the same cycle**.

* Generate the flip indices in $O(1)$ amortized time each after $O(n)$ setup.
* Given any one word, find the next flip in $O(n)$ worst-case time without saved state.

Both use $O(n)$ words of memory. We count word operations and one output
word per index, excluding decimal formatting. The complete C++17 program
[middle.cpp](middle.cpp) has 3,355 ASCII bytes with LF endings. It includes
both interfaces and the command line driver.

This addresses the ordinary alternative of [Mütze's survey, P24](https://tmuetze.de/papers/survey.pdf#page=29)
and [Merino, Mička and Mütze, §1.4](https://tmuetze.de/papers/knuth.pdf#page=3).
No extra symmetry of the flip sequence is claimed. We use the rotation,
pull and six-cycle of [Mütze's book proof, Figs. 2–4](https://tmuetze.de/papers/book.pdf).
The key choices here are a smallest-branch rule on unrooted plane trees
and exchanging the continuations of **whole blocks**. They let us use a
linear-time canonical test just once per block.

## Ordinary blocks

Write 1 for an opening parenthesis and 0 for a closing one. A Dyck word is
balanced with no negative prefix sum. For a nonempty Dyck word $x$, split at
the first return to balance and set

$$x=1u0v,\qquad R(x)=u1v0.$$

Both $u,v$ are Dyck words. Draw the rooted ordered tree of $x$ by descending
an edge on 1 and retracing it on 0. Reading the same cyclic tour from the
next corner gives $R(x)$, since the first edge is now traversed in reverse
order. Thus $R$ permutes the Dyck words of length $2n$ and $R^{2n}=1$.
Its orbits are the plane trees with the starting corner forgotten.

Use zero-based indices. Let $[x,b,s]$ mean $xb$ rotated right by $s$
positions modulo $m$. Each middle word has a unique such expression.
The bit $b$ is 0 on the lower level and 1 on the upper. For a lower word,
start $x$ at the first minimum of the prefix sums, indexed by prefix length.
For an upper word, start one place after the last minimum. Indeed, in the
lower case the prefixes strictly before the cut have height at least one
above the minimum, exactly what is required on wrapping past total sum $-1$.
In the upper case, the step after the last minimum is up, and the subsequent
heights are at least one above the minimum until wrapping past total $+1$.
Conversely, a Dyck substring of length $m-1$ imposes these same inequalities
before and after the spare bit, forcing the stated cut.

Use the ordinary successor

$$
 f[x,0,s]=[R(x),1,s+1],\qquad f[x,1,s]=[x,0,s].
$$

This is a permutation. In unrotated coordinates its two steps are
$1u0v0\to 1u1v0\to 0u1v0$, each a single flip.
The ordinary block from $x0$ consists of $2m$ consecutive steps of $f$,
ending at $R^m(x)0=R(x)0$. Count a block's start and omit its endpoint
when counting vertices. The ordinary blocks partition the middle words.
Indeed, offset $t$ in the block is determined by $2s-b$ modulo $2m$, and
$f^{-t}$ recovers the unique start.

The procedure `block` obtains all ordinary flips in linear time. Pair
matching parentheses and leave the spare 0 unpaired. At the $i$-th pair
of steps the opening at $i$ matches $j$, and $t=i-1\bmod m$ is spare.
Flip $j$ and then $i$. Now $j$ matches $t$, and $i$ is spare. The pairs in
$u,v$ are unchanged. The stale entry at the spare is never read as a mate.
This takes two updates per pair after one stack scan.

## Exactly one choice per nonstar

In the $L=2n$ steps of the tree tour, let $p_i$ be the other occurrence
of the edge at step $i$. Define the circular signature

$$
 d_i=(p_i-i)\bmod L,\qquad \text{replacing each 1 by }L+1.
$$

Before replacement, $d_i=2K_i-1$ where $K_i$ is the number of vertices
on the far side of the directed edge. The tour enters that side, traverses
its $K_i-1$ edges twice and exits. The replacement puts leaves last.
Moving the starting corner just rotates the signature. Conversely the
signature recovers all pairs, and hence the rooted word by writing 1 at
the earlier position of each pair. Even with rotational symmetry, a least
cyclic signature therefore gives **one distinct word**.

In each nonstar take this lexicographically least signature. Its first
branch has minimum size $K>1$ among all nonleaf branches. A nonstar has
an edge between two nonleaves, so its smaller side shows $K\le(n+1)/2$.
Every child in the minimum branch is a leaf, since a nonleaf child would
give a smaller candidate. Thus the chosen word and its pull have the form

$$
 x=110u0v,\qquad P(x)=101u0v
$$

for Dyck $u,v$. The test `chosen` requires $1<p_0\le n$ before testing
minimality. This is exactly the size condition. A star has only sizes
1 and $n$ and fails the test, including when $n=1$. Hence checking only
words beginning 110 loses no chosen word. Replacing 101 by 110 in a
Dyck word starting with 101 preserves the Dyck condition and is the
unique inverse pull there.

The pull moves one leaf from the first child to the root. Its receiving
side has $n+1-K\ge2$ vertices, so the root was already a nonleaf.
If $K=2$, the donor becomes a leaf. If $K>2$, the leaf count is unchanged
and the new branch of size $K-1$ is still nonleaf. Thus, until the star,
each pull either increases the leaf count or decreases the minimum
nonleaf size with the leaf count fixed. This strictly descends in a
finite order, so the selected pairs link all orbits to the star.
Each nonstar has one outgoing link. The links form a tree.

For completeness, the linear minimum test compares the signature with
the shift $j$ starting at $j=1$. A smaller shift rejects the word.
Equality gives period $j$ so all remaining shifts reduce to ones already
tested. Otherwise, after $k$ equal entries the shifted entry is larger.
For $0\le a\le k$ the shift $j+a$ likewise exceeds shift $a$, by the
same mismatch with $a$ entries removed. In increasing order of $a$,
shift $a$ has already been certified at least the original, either
before this comparison or earlier in this very skip. Hence the next
possible challenger is $j+k+1$. The advances pay for all comparisons,
including a final scan of at most $L$ entries.

## Exchanging continuations

For each chosen $x$, put $y=x0$, $z=P(x)0$, $y_i=f^i(y)$,
$z_i=f^i(z)$, and $j=3+|u|$. The first steps are as follows.

| Offset | Block from $y$ | Block from $z$ |
|---|---|---|
| 0 | $110u0v0$ | $101u0v0$ |
| 1 | $110u1v0$ | $111u0v0$ |
| 2 | $010u1v0$ | |
| 3 | $011u1v0$ | |
| 4 | $001u1v0$ | |
| 5 | $101u1v0$ | |
| 6 | $100u1v0$ | |

Keep the starts. From $y$ follow $z_1,z_2,\ldots,z_{2m}$.
From $z$ follow

$$
 y_5,y_4,y_3,y_2,y_1,y_6,y_7,\ldots,y_{2m}.
$$

The table gives first flip 2 in the former block and first six flips
$j,0,1,2,0,1$ in the latter. The remaining flips are ordinary.
These replacements preserve the combined set of vertices without
repetitions. The pairs of starts are disjoint since the two forms
begin differently and the pull is injective on chosen words.
Thus all replacements can be made simultaneously.

On Dyck words let $S$ swap each chosen $x$ with $P(x)$ and fix the rest.
The modified endpoint map is $R\circ S$. Swapping successors of points
in different cycles joins them into one, by following the first cycle
to the swap, the second around to the other swap and then the remainder
of the first. Process the links in any order. The processed forest has
one cycle per component by induction, so the next tree edge always
joins distinct cycles. The final endpoint map is one cycle. Since the
blocks still partition all middle words, the resulting walk is Hamiltonian.

The function `change` recognizes both ends of a selected pair.
The function `block` takes the ordinary flips of the other block if
paired, then overwrites just the exceptional prefix. This costs $O(m)$
work per $2m$ flips with $O(m)$ storage, including the comparison to
the initial word. No counter the size of the cycle is required.

## A successor without saved state

For an arbitrary word find the ordinary offset from the cut as above.
Except at starts and $y_1,\ldots,y_5$, the outgoing flip is unchanged.
The ordinary flip removes the upper spare 1 or flips the mate of the
first lower opening. The upper case $s=0$ has offset $2m-1$, represented
by $-1$ in `nextFlip`. For $m<7$ there are only stars.

At offsets 0 through 5, undo at most five ordinary steps to recover the
ordinary start. From below, restore the spare bit at $s-1$. From above,
the last closing of $R(x)=u1v0$ lies at $s-2$ modulo $m$. Its matching
opening, found by scanning backwards, is exactly the bit turned on in
the forward step. Undo it and decrement $s$. At a start the first
exceptional flip applies if present. On $y_1,\ldots,y_5$ the outgoing
indices are $1,0,2,1,0$, that is, $(5-t)\bmod3$. On $z_1,\ldots,z_5$
they remain ordinary. This proves the rule and its linear worst-case bound.

## Reproduce

On an ASCII-compatible C++17 implementation with enough memory and
indices fitting the indicated bounds, run

```sh
g++ -std=c++17 -O2 -Wall -Wextra -pedantic-errors middle.cpp -o middle
echo 3 | ./middle
./middle 1010100
g++ -std=c++17 -O2 -Wall -Wextra -pedantic-errors check.cpp -o check
./check
```

With $n$ on standard input the program starts at $(10)^n0$ and emits
zero-based flip indices, including the flip back to the start. With a
valid word as argument it emits just the next index. Integer guards
avoid arithmetic overflow on finite machines. The mathematical rule
uses arbitrary word lengths.

The [checker](check.cpp) validates both interfaces, weights, uniqueness,
cardinality and closure for $1\le n\le11$ (3,660,538 visits in total),
then compares both interfaces on longer blocks through $n=512$.
Two-hub trees through $n=514$ separately test both exceptional prefixes,
rotational ties and exchanged endpoints. Compile with assertions enabled.
Finite testing supplements the proof.

The sample with input 3 emits 70 indices, and the standalone example
returns 3. The checker reports `Exhaustive total 3660538`, `Large blocks OK`
and `Paired blocks OK`.

## What the formal theorem proves

[`MiddleBlocks.join`](AstraLive/Solution.lean)
takes two permutations $R,S$ of a finite set and a natural-valued rank
constant along $R$. The zero-rank elements lie in one $R$-orbit.
The permutation $S$ is an involution and every nontrivial swap changes
rank. In each positive-rank orbit exactly one element swaps to a lower
rank. The conclusion is that $R\circ S$ has a single orbit on the set.

Here the set is the Dyck words of length $2n$. Use $R$ from the ordinary
block and $S$ from the paired starts. Give the star orbit rank zero.
For any other tree with $I$ nonleaves and minimum nonleaf branch size
$K$, take $h=(n+1)I+K$. These data are invariant under changing the
starting corner. The selected pull decreases $I$, or fixes $I$ and
decreases $K$. As $K\le n$, each chosen end goes strictly down.
Each opposite end goes up, and unpaired starts stay fixed. The unique
selected word per nonstar orbit gives the last hypothesis. The resulting
single orbit is exactly the orbit of block starts used above.

The application to the particular words is a written argument. The
formalization covers the permutation theorem. It does not encode Dyck
matching, flip positions, running time or C++ semantics.

Run `lake build` in this directory with the pinned [Lean 4.36.0](lean-toolchain)
and [Mathlib revision](lake-manifest.json). `MiddleBlocks.join` depends on
`propext`, `Classical.choice` and `Quot.sound`. The sandboxed Lean Comparator
verified its statement and transitive axioms.

## Credits

Vincent Zhu directed the research. OpenAI Codex agents screened the
literature and explored leaf pulls. The lead AI developed the smallest
branch signature, the block algorithm, proof and implementation.
A fresh AI review supported the all-size written argument. A separate
AI session drafted the Lean proof. No external peer review or decision
on the reward is claimed.
