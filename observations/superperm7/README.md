# A restriction on seven-symbol superpermutations built by cycle splicing

Vincent Zhu (research direction) · Version 1 · 16 December 2026

AI developed the argument and implemented the search. A separate AI review
reproduced the counts with an independent implementation. See the
[prior work comparison](../../PRIOR-WORK.md#seven-symbol-cycle-splicing).
This work has not been peer reviewed.

The [question](https://brick.blue/problems/superpermutation-7) asks for a word
shorter than 5905 on seven digits containing each permutation contiguously.
Here is a finite obstruction for one construction. It leaves the question open.

## Construction and result

Use all 720 circular orders (necklaces) of seven different letters. Each
represents seven permutations joined by unit left rotations. Form one open
path, called the kernel, through some distinct necklaces. Visit each chosen
necklace in seven successive permutations starting with a specified rotation,
using six unit steps. Bridge from the last permutation to the start of the
next necklace by appending $w$ symbols, $2\le w\le7$. Every order of the
missing symbols is allowed. Start the remaining necklaces as separate
directed cycles of unit rotations.

Group kernel necklaces into runs, with successive necklaces of a run joined
by bridges of weight two. For $r$ runs and $C$ visited necklaces, put

$$
L=r+\sum_{\text{between runs}}(w-3),\qquad S=C-5L.
$$

Complete the path by ordinary splices. Fix a letter and a circular order of
the other six letters. This specifies six permutations $p$ ending in that
letter, obtained by rotating their first six entries. Each is the head of a
unit edge from its right rotation. If all six edges are present in six
different components, replace them by edges of weight two to the next heads
in cyclic order. That is, from $gabcdef$ go to $bcdefag$ instead of $abcdefg$.
This merges the six components, preserving the open ends if present.
Different splices use disjoint sets of unit edges. There are 840 choices.

**Finite result.** In this model, length at most 5904 requires $L\ge49$.
This includes nonstandard bridges. The bound concerns the starting kernel.
It does not bound the length of an arbitrary superpermutation.

## Why the test suffices

A run starting with $abcdefg$ must use $bcdefag$ next if it continues.
The other possible suffix gives a rotation already used. Thus at most six
necklaces occur in a run. The kernel has initial word length
$7+6C+2(C-r)+3(r-1)+(L-r)=4+8C+L$. Each unused cycle adds seven
units of edge weight and every splice adds six. Connecting all components
takes $(720-C)/5$ splices. Consequently $5\mid C$ is necessary and the
final length is $5908-S/5$. We need $S\ge20$.

Let $M(k)$ maximize $S$ for kernels with $L\le k$, including an empty
kernel of score zero. Removing a last run gives
$M(k-1)\le M(k)\le M(k-1)+1$. To compute the next entry, test for the
upper endpoint. Relabel the initial permutation to the identity and
enumerate every run length up to the first repeated necklace. For a prefix
with score $s$ and budget $b$, the remaining gain is at most $M(k-b)$,
since dropping the bridge surcharge and ignoring collisions can only help.
An incoming surcharge $d=w-3$ costs $d$ in budget and $5d$ in score.

The code computes the exact table up to 40, then continues by the upper
increment of one. For each budget, a bridge of weight at least five splits
a kernel into two nonempty pieces. With first budget $i$ their combined
score after the charge is at most
$M(i)+M(k-i-d)-5d$. The code checks, using previously established upper
bounds for both terms, that this falls short of the current test for
$d=2,3,4$. For $k\le40$ the probe threshold is at most 20. From 41 to
48 the comparison uses 20 directly. Thus listing all six and all 24 suffix
orders at weights three and four suffices, even for the final traversal.

Contract the kernel and label every other necklace separately. Discard any
splice using a removed edge, including the missing outgoing edge at the
path's end. Within a run, all missing edges have heads that differ
by rotating the first six entries, so they block the same splice.
Any splice that repeats a component can be permanently removed.
For a component outside the root, branch on its first selected incident
splice in list order. This can be done immediately. In any successful set,
each chosen splice must merge six components even after reordering, since
the final equivalence relation is unchanged and losing fewer than five
components at any step cannot reach one. The search excludes earlier
siblings and repeats after contraction. An isolated component fails.

## Replay and limitations

Run [the checker](kernel.cpp) from this folder in Linux with assertions enabled.
The replay used GCC 15.2.0.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic kernel.cpp -o kernel
./kernel
~~~

The first budget for score 20 is 40. For budgets 40 through 48 in order,
the numbers of kernel encodings tested for completion are
6, 14, 58, 196, 744, 2022, 7372, 21570 and 64333. All 96315 tests
fail. These count encodings with a fixed starting permutation, allowing
multiple encodings of the same word. As a positive control the code finds
a completion of the published 390-necklace kernel with score 15.
This is a C++ computation. No formal replay of the enumeration.

The [August 2026 construction](https://groups.google.com/g/superpermutators/c/D5sKkV2jBuc)
uses [Egan's search](https://github.com/superpermutators/superperm/blob/master/PermutationChains/PermutationChains.c).
The [corrected November search](https://github.com/terramind-org/frontier/pull/22)
also uses the scoring formula. The [December obstruction](https://isitsolved.com/journal/2612.00739/local-obstructions-to-shortening-seven-symbol)
addresses local changes and a particular 339-block model. Our cutoff
covers all encodings above with $L\le48$, without fixing a parent word.
Earlier searches may overlap. Priority is unassessed.

A larger single kernel, several disjoint starting chains or split visits
to necklaces could escape this check. A useful next test would exploit
the incidence structure of the remaining splices to constrain long kernels
before their last run.
