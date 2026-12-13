# Verification of the coloring and partition lemmas

Vincent Zhu (research direction) and OpenAI Codex (construction, formal proof and checks) · v3 · 13 December 2026

## Lean scope

The [second proof](AstraLive/Rank.lean) checks the rank bound from [the moment argument](MOMENTS.md). For each column $`j`$ of a rational matrix $`A`$, assume there is a vector $`u`$ with $`u_j\ne0`$ and $`A\operatorname{diag}(u)A^T=0`$. Then $`2\operatorname{rank}(A)`$ is at most the number of columns. A finite avoidance argument combines the vectors, after which rank-nullity applies. The interval tests, distributional claims, lattice enumeration, cube estimates and [partition theorem](PARTITIONS.md) remain written. Separate AI sessions reviewed these arguments. The interpolation weights are fixed before constructing the coloring.

For [the unequal-radius proof](ADAPTIVE.md), take $`w_i=(B_i-A_i)/\Lambda`$. Its inequalities (6) and (8) imply the mean bound and both score comparisons after rounding. The new volume estimate and the shift selection are written arguments.

The [selection lemma](SELECTION.md) uses two lists. The [formal statement](AstraLive/Solution.lean) proves that one of their sampled entries detects an increase above $`\delta/8`$, assuming a common lower bound $`w_i-\delta`$ for both score differences with mean of $`w`$ at least $`2\delta`$. The hypotheses also require the key bounds, the tests on the two objects and victories against all opposite bad indices in one orientation. The [model](AstraLive/Model.lean) defines the relaxed inequalities, including a strict inequality on the left and a weak one on the right. In the [coloring proof](README.md) take $`w_i=(B_i-A_i)/(PW)`$.

Separate AI sessions reviewed the argument and drafted the Lean code. The [entry module](AstraLive.lean) prints the axioms of `ScoreLists.detect` and `DigitMoments.rank_le_half`. The default kernel accepted the exported solution with only `propext`, `Classical.choice` and `Quot.sound`. The sampling argument, existence of the lists and orientation, spread lemma, palette bound and uniform-set application remain written arguments. AI review does not constitute peer review.

With [elan](https://github.com/leanprover/elan) installed, run the following in this directory. The project pins Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

~~~sh
lake exe cache get
sh check-lean.sh
~~~

The [replay script](check-lean.sh) builds the project and checks the export with the default kernel. Expect `Lean default kernel accepts the solution`. Import-style warnings may appear.

## Finite checks

For the unequal radii, the checker enumerates three points on a 96-unit circle using the 24 shifts from the proof. Rotating by grid steps allows the least point to be below 4. For every resulting multiset it checks that at least 18 shifts remain after discarding nearby shifts and that the minimum sum of reciprocal fractional distances is at most 48. It also checks the no-wrap conclusion when the increment is at most one fourth of the distance of either endpoint from a reset.

From this directory run `python3 -B check.py` using Python 3.7 or later, assertions enabled. The digit test uses three bases and includes every small positive step allowed by a pair's bin and residue tests, with both signs covered by reversal. For index gap $`g`$ the step can be a multiple of $`H!/g`$. Expected counts follow.

~~~text
Span, affine cases, wraps excluded 3 3643 71
Span, affine cases, wraps excluded 4 18971 711
Span, affine cases, wraps excluded 5 169287 5533
Squared norm identities 208
Rising increments 755
Shift multisets, no-wrap tests 18052 14520
Compatible edges, different tests 30240 14544
~~~

The [checker](check.py) tests small planar norm identities, exact scores on one grid and the two-list contradiction for binary scores on six coordinates. It does not generate a coloring with the asymptotic palette.

## Partition checks

Run `python3 -B check_partition.py` here with Python 3.7 or later, assertions enabled. The [finite checks](check_partition.py) enumerate two bin tests including composite order, all multisets of 4, 6 and 8 points in the binary three-cube and selected pairs of two- and three-dimensional cubes. These include every pair of two-dimensional cubes with nonzero steps modulo five. They check a column isolation criterion above the rank threshold and the feature ranks at defects up to two. The bin counts give passing assignments, those with a nonzero step and repeated nodes, and those with a nonconstant lift. Expected output follows.

~~~text
Four terms 1439 0 892
Repeated nodes possible 1440 720 0
Moment multisets, within rank bound 8481 7355
Cube dimension, counts by defect 0,1,2,3+ 2 6 27 33 6412
Cube dimension, counts by defect 0,1,2,3+ 3 6 72 121 239
~~~

The tests exercise small instances. They do not sample a partition with the asymptotic parameters.
