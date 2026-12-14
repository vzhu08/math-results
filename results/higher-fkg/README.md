# Increasing events and the limits of covariance tests

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proofs, literature comparison,
finite searches, checks and Lean formalization. These are
proposed written proofs. Three algebraic steps have separate
Lean proofs.

## A counterexample on three bits

Can one recognize a law on a finite poset as an increasing
image of independent bits by lifting its covariance to the
covering edges? [Gladkov's 2025 dissertation, Conjecture 5.5.1](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122)
asks whether feasibility of the matrix test in a neighborhood
is sufficient.

[The counterexample](CUBE.md) gives an open set of laws on
the three-bit cube. All admit positive definite lifts with
strictly positive Gram factors. None can even be approximated
by increasing images of independent bits. A point in the set is

$$
 (1-10^{-12})(15,11,11,13,11,13,13,13)/100+10^{-12} e_7
$$

in binary mask order. Eight orbits of squares give the matrix
certificate before adding the small atom at the top.
We believe [the refutation](../../PRIOR-WORK.md#neighborhood-realizability)
is new.

## Independent pairs in a limit

The obstruction is a [quantitative independence theorem](KAHN.md).
For increasing events $A,B,C$ set
$\delta=\operatorname{Cov}(AB,C)+\operatorname{Cov}(AC,B)$,
using juxtaposition for intersection. We prove

$$
 (P(A)\operatorname{Cov}(B,C))^3
 \le 288\,\delta(2+\log(2/\delta))
$$

for all limits of increasing images of independent bits.
The right side is zero at zero. This extends
[Kahn's Theorem 2](https://arxiv.org/pdf/2210.08653#page=2)
to limits. The proof makes a function of the event probabilities
convex in each bit bias, using two entropy terms to control
the error from differentiating a conditional probability.

## Higher correlations

We prove [Sahi's correlation inequality on sparse graphs](GRAPH.md)
at every order. Each function is increasing and nonnegative on
the endpoints of an edge of a 2-degenerate multigraph with
independent bits at the vertices. Clearing the bias denominators
gives nonnegative coefficients. A shared bit produces a term
involving the intersection of its two residual events.

[The general conjecture](https://arxiv.org/pdf/2107.09838v2)
remains open. In particular the general three-event conjecture
would give the linear bound $P(A)\operatorname{Cov}(B,C)\le\delta$.
A [finite obstruction](PROFILES.md) rules out one proposed
induction from exchangeable triples. It concerns the induction
only.

## Verification

Run the scripts using Python 3.12. Only the last requires
NumPy, tested at 2.1.3.

```sh
python3 check_cube.py
python3 check_graph.py
python3 check_profiles.py
```

- [Cube check](check_cube.py) verifies the covariance identity,
  positive pivots and strict gap by exact arithmetic. The
  additional seven-point check of convexity on 8,000 triples
  uses floating-point logarithms.
- [Graph check](check_graph.py) tests the switch algebra at
  12,288 inputs and expands the integer polynomials for 316
  multigraphs and the complete graph on four vertices.
- [Profile check](check_profiles.py) verifies the finite
  obstruction using integer tensor contractions on 24,672,560
  unordered triples of test restrictions.

With the [Lean toolchain](lean-toolchain) and
[pinned Mathlib](lakefile.toml), use

```sh
lake update
sh check-lean.sh
```

The [script](check-lean.sh) checks and replays three declarations
in [Higher.lean](Higher.lean).

- `CubeCertificate.covariance` proves the identity of quadratic
  forms over an arbitrary commutative ring.
- `KahnBound.curvature` proves the scalar estimate from (4)–(6)
  of the quantitative argument, assuming the specified inequalities.
- `HigherFKG.shared_switch` proves the switching comparison
  in a partially ordered ring with the indicated differentiation
  identities and factor signs.

The extension to a neighborhood, the calculus of the event
probabilities and the graph induction are outside Lean.
