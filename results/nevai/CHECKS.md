# Verification and limitations on 16 December 2026

[Written proof](README.md) · [multiplicity](MULTIPLICITY.md) ·
[elementary transport](ELEMENTARY.md) · [dated prior work](../../PRIOR-WORK.md#the-quartic-freud-recurrence)

## Reproduction

From this directory run `python -B check.py` with assertions enabled.
The checks use Python 3.12 and the standard library.

* Exact rational substitution gave first exits $3,8,11,2$ for
  $A=3,K=-7$ and $3,6,5,2$ for $A=1,K=-150$.
* At the stated sufficient thresholds, $A\in\{1,2,4,8\}$ and
  $m\in\{2,6,12,24\}$ gave 400 certified trial exits. For the second
  family the initial positive quadratic root is enclosed by adjacent
  dyadics using integer square root. Every subsequent reciprocal is
  rounded outward. At 512 and 1024 binary places some intervals included
  zero before a strict sign could be certified. At 2048 places every
  required prefix was strictly positive and every exit strictly negative.
* The local energy and flow defect identities passed 13,068 cases with
  zero or negative boundary. The array checks cover 1,320 update
  residuals and 1,950 instances with equality in the nested-sum bound.
  Finite tests alone cannot prove an infinite solution.

## Independent review

Two independent AI reviews supported the written arguments. One
covered the main theorem, logarithmic constant, limiting arguments and
rational certificates. The other covered the elementary proof for $A=0$.
These reviews are fallible. There has been no human peer review.

## Lean replay

The [shooting theorem](AstraLive/Shooting.lean)
`FreudShooting.three` establishes the **infinite conclusion** at
$A=1,K=-150$. For every one of the three displayed endpoint pairs
it supplies a sequence with first entry strictly between the endpoints,
zeroth entry 1, all later entries positive and equation (1) at every
index $i+1$. Disjointness of the intervals gives three different
solutions. The proof uses a continuous recurrence with all denominators
capped below at $1/1000$. A trial is bad at $n$ if all earlier entries
are positive and the entry at $n$ falls below the cap. Two bad indices
must have the same parity. Connectedness produces a point in neither
bad set. At that point every denominator is at least the cap, so the
original recurrence holds without any modification.

[Two finite-array lemmas](AstraLive/Arrays.lean)
establish the exact one-step defect formula and the sharp
nested-sum estimate. In `FreudArrays.step` take the five sites centered
at $n$, setting $b=0$ at $n=1$ (so the left defect vanishes) and $e=0$
at $n=L-1$. When $L=2$ both apply. In `FreudArrays.propagate` take
$p=L-i$, $G(n,j)=G_n(j)$, $\epsilon=BdhL^4$, $c=2CLh$ and terminal
bound $BL^2$ in the notation of the supplement. The formal conclusion
uses $\binom{j}{s}$ at round $j$, bounded above by $\binom{R}{s}$.

AI assistants drafted the formal proofs. Run `lake build` from this
directory to compile both files with the supplied toolchain and package
definition. The sandboxed Comparator verified all three declarations
with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Their transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

The general parity lemma, classification for all parameters, logarithmic
multiplicity estimate, compactness steps and complete zero-boundary
transport are written proofs. Formal coverage is confined to the
counterexample and the two stated array lemmas.
