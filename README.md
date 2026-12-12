# Mathematical results

Each entry pairs a mathematical argument with a standalone Lean 4 proof. The index links to the precise statements and prior work. Vincent Zhu directs the research. Each result documents how AI contributed.

## Results

| Area | Result | Proof and sources | Lean |
| --- | --- | --- | --- |
| Automata theory | Continuum many pairwise incomparable noncomputable atoms in the finite-state transducer degrees. Proposed solution to both parts of Open Problem 5 of Endrullis, Klop and Bakhshi. | [Research note](results/transducer-atoms/README.md) · [PDF](results/transducer-atoms/note.pdf) · [Prior work](results/transducer-atoms/README.md#prior-work) | [Main theorem](results/transducer-atoms/proof/Atoms/Noncomputable.lean) |
| Graph theory | A tree on 33 vertices has three inflection points in its node reliability. The same holds for every larger singly subdivided star. | [Research note](results/node-reliability/README.md) · [PDF](results/node-reliability/note.pdf) · [Prior work](results/node-reliability/README.md#prior-work) | [Main theorems](NodeReliability.lean) |

## Checking a proof

### Transducer degrees

This result has a [standalone Lean project](results/transducer-atoms/proof). Follow the [build and kernel replay instructions](results/transducer-atoms/README.md#verification) in the research note.

### Node reliability

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. The toolchain and Mathlib revision are pinned.

The following shell commands fetch only the relevant Mathlib cache entries and build the graph theory result.

```sh
lake exe cache get \
  Mathlib.Combinatorics.SimpleGraph.Acyclic \
  Mathlib.Algebra.BigOperators.Group.Finset.Powerset \
  Mathlib.Basic.Real.Basic \
  Mathlib.Analysis.Calculus.Deriv.Pow \
  Mathlib.Analysis.Calculus.Deriv.Mul \
  Mathlib.Analysis.Calculus.MeanValue \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Calculus.LocalExtr.Rolle \
  Mathlib.Analysis.Complex.ExponentialBounds \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring \
  Mathlib.Tactic.IntervalCases
lake build NodeReliability
```

For a separate kernel replay, export the four statements with their transitive dependencies and check the export in an empty Lean environment.

```sh
lake env leanexport NodeReliability -- \
  NodeReliability.tree_one NodeReliability.tree_three \
  NodeReliability.counterexample NodeReliability.brown_mol_false \
  > .lake/node-reliability.export
lake env leanchecker --from-export .lake/node-reliability.export
```

The expected message is `Lean default kernel accepts the solution`. The [entry module](NodeReliability.lean) prints the axioms of the main results. They use only `propext`, `Classical.choice` and `Quot.sound`.

## Reading the results

The Lean statements specify exactly what was verified. Each write-up identifies the source question, explains the argument, and distinguishes the mathematical result from what the literature search establishes about priority. The proofs and write-ups were developed with AI assistance.
