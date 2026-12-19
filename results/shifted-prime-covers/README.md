# Shortest covers by distinct moduli of the form p − 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](Atlas.lean) · [Enumeration](classify.py) · [Prior work](../../PRIOR-WORK.md#short-shifted-prime-covers)

**Vincent Zhu** directed the research. OpenAI Codex developed the argument, proof files, computations and exposition. Separate AI sessions checked the argument and assisted with formalization. Version 1, 19 December 2026.

## Result

Allow all odd primes, including 3. A finite system of congruences with pairwise distinct moduli p − 1 covers the integers only if it has at least **eleven classes**. The least possible common multiple of the moduli is **360**. These two minima require different covers.

| Classes | Least common multiple | Covers | Up to translation | Up to affine equivalence |
|---:|---:|---:|---:|---:|
| 11 | 576 | 2,304 | 4 | 2 |
| 12 | 360 | 34,560 | 96 | 12 |

This table exhausts irredundant covers with at most twelve classes. Affine equivalence means simultaneous translation and multiplication by a unit modulo the least common multiple. A class counts once regardless of the choice of representative.

The [Erdős 273 variant allowing 3](https://isitsolved.com/atlas/conjectures?q=ErdosProblems%2F273) asks only for existence on the natural numbers. Selfridge found a cover using divisors of 360. We believe the global size minimum, the optimality of the period 360 and the classification through twelve classes are new, with moderate confidence. See the [dated comparison](../../PRIOR-WORK.md#short-shifted-prime-covers). The main question with p ≥ 5 remains open.

## Method

For an irredundant cover, Simpson's inequality bounds the weighted sum of the prime exponents of the common multiple. The number of available divisors must exceed that sum. Just three candidates survive, and one has a redundant class. At period 576 two ternary choices determine the cover after translation. At period 360, one parity reduces to a cover modulo 180. The classes with moduli dividing 36 miss exactly one residue, whose five lifts must be assigned bijectively to the other five classes.

## Verification

The classification and lower bounds are written arguments. Run `python -B classify.py` with Python 3.7 or later, with assertions enabled. The script uses trial division, enumerates residue assignments with an upper bound on remaining coverage and identifies orbits. It prints the two rows above and the excluded period 1152. It uses Simpson's inequality and the forced parity split proved in the paper.

[Atlas.lean](Atlas.lean) proves **existence** with eleven classes for `ErdosProblems/273#Erdos273.erdos_273.variants.three`. It uses the [official statement](https://github.com/google-deepmind/formal-conjectures/blob/d824babbad769d5dfaf05b19bed6958b6649987b/FormalConjectures/ErdosProblems/273.lean) and [strict covering definition](https://github.com/google-deepmind/formal-conjectures/blob/d824babbad769d5dfaf05b19bed6958b6649987b/FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean). The theorem `Erdos273.covering_of_table` turns a finite table into a cover by translates of ideals of the natural numbers.

Use a clean checkout of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) at `d824babbad769d5dfaf05b19bed6958b6649987b` with Lean and Mathlib 4.33.1. Put the single file at its root. On Linux run

```sh
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«273»'
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -o Atlas.olean Atlas.lean
leanchecker --verbose Atlas
printf '%s\n' 'import Atlas' '#print axioms Erdos273.solution' \
  'example : type_of% Erdos273.erdos_273.variants.three := Erdos273.solution' > Audit.lean
lean Audit.lean
```

The source problem file includes unproved statements. The application above checks the type of our solution. Its only transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The kernel replay and type check passed locally. The optimality and counts in the table lie outside the Lean theorem.
