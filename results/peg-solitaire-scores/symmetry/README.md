# Lean verification of symmetric greedy peg solitaire

[SmartGame.symmetric_degree](AstraLive/Solution.lean) checks the same central vacancy on the 33-hole board used in the [paper](../paper.pdf). With the specified coefficients on single holes and adjacent pairs, every maximizing sequence can proceed through step 31 and ends with just the center occupied. For every real priority function on directed jump types defined by zone triples, Lean checks that at least one sequence of maximizing legal moves stops with two or more pegs.

The paper identifies the zone triples with dihedral jump orbits and reduces invariant affine scores to priorities on those orbits. Those reductions are written. The result leaves favorable tie choices and other initial vacancies open.

Run the pinned package with Lake. [Check.lean](Check.lean) shows the precise declaration and prints its axioms. The standalone Lean package is licensed under [Apache-2.0](LICENSE).
