# Verification on 16 December 2026

[Proof and fixed-line test](README.md) · [Polygon reduction](POLYGONS.md)
· [Prior work](../../PRIOR-WORK.md#soifers-six-class)

An independent AI review supported the geometric criterion, polygon
reduction and bit bound for the specified inputs. It prompted the
addition of a direct four-point lower bound. There has been no human
peer review.

## Executable checks

Use Python 3.12 and `z3-solver==4.13.4.0` to reproduce the tests. Only
the all-lines procedure and its tests require Z3. From this folder run

```sh
python -B check.py
python -B crosscheck.py
```

* The fixed-line test returned checked five-point certificates for
  147 rational members of (3) including endpoints in $c$. All 21
  limiting cases with $a=2$ failed on **that line**. This makes no
  all-lines assertion about them.
* The extended pentagon in the proof fails on its five vertices.
  Two successful witnesses passed the independent test on polygon
  sides and ten triangles, including the one returned by the algorithm.
* The solver returned negative on a triangle, a square and a hexagon
  affinely equivalent to the regular hexagon. It returned a verifiable
  witness on the pentagon with vertices $(0,0),(7,0),(12,7),(8,11),(0,7)$.
  A solver negative depends on Z3 and is not a formal certificate.
  The mathematical decision procedure does not depend on its speed.
* With seed 1077, substitution in the polynomial system agrees with
  direct rational section comparisons on 1,806 generic samples,
  including 311 positives. These tests exercise the strict inequalities
  and both clipping cuts. They do not establish universal correctness.

## Formal scope

In namespace `ThreeChords` the [solution](AstraLive/Solution.lean)
covers four steps of the written proof.

* `turn` derives the positive determinant (2) from the normalized
  ear, diagonal and total-area inequalities.
* `project` obtains (1) from the witness parameters, chord containment
  and the two projection bounds.
* `choose` proves both directions of the equivalence between (1) and
  the existence of interior bottom and top abscissas with the required
  inequalities, assuming $s>0$, $s>1+1/s$ and $l<r$.
* `stretch` checks the ten strict determinant inequalities after a common
  stretch by any factor greater than one. Keeping the points in the
  body is the separate interior argument.

The geometric interpretation, triangulation, perturbation at the
minimizer, endpoint continuity, existence of a sufficiently small
stretch, lower bound and polygon decision procedure all use written
proofs. The complete classification has no end-to-end Lean verification.

An AI assistant drafted the Lean proofs. Run `lake build` here with
the supplied toolchain and package definition. The sandboxed Comparator
verified the four declarations with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Their transitive axioms
are `propext`, `Classical.choice` and `Quot.sound`.
