# Subtree polynomials and tree reliability

**Vincent Zhu** · Research direction

[Results by subject](../README.md) · [Lean replay and exact checks](VERIFICATION.md) · [Prior work and claim boundaries](prior-work.md) · [Versions and citation](../../VERSIONS.md)

| Note | Result | Evidence |
|---|---|---|
| [Prescribed reliability intersections](crossings.md) | Any integer polynomial times the cube of the variable occurs as a subtree polynomial difference of equal-order trees of maximum degree at most four. Their reliability curves can meet at exactly any prescribed finite set of rational probabilities in (0,1). | [Lean](VERIFICATION.md#crossings-and-reconstruction) · [Finite checks](verify.py) |
| [Reconstruction from local subtree counts](reconstruction.md) | Two nonisomorphic 30-vertex trees have identical global counts and matched local counts, answering a question of Bartha and Burcsi. A written argument gives an exponential decay bound for the proportion of distinct data sets, for both rooted subtree vectors and full local data on unrooted trees. | [Lean for the pair](VERIFICATION.md#crossings-and-reconstruction) · [Written asymptotics](reconstruction.md#why-the-proportions-decay-exponentially) |
| [Inflection points of a single reliability curve](INFLECTIONS.md) | A singly subdivided star has exactly three interior inflection points from order 33 onward and one at orders 4 through 32. The first example refutes Brown and Mol's conjecture. | [Lean and exact checks](VERIFICATION.md#inflection-points) · [Illustrated PDF](inflections.pdf) |

The [prior-work record](prior-work.md) credits the previously known seven-vertex pair and explains why the 2022 claim for intersections of general graphs needs care. It includes the checks of public AI-assisted work. These are proposed results. The notes have not been peer reviewed.

<a name="formal-scope"></a>

## Formal scope for crossings and reconstruction

[Crossings.lean](Crossings.lean) imports the crossings and reconstruction modules and audits the following nine statements in namespace `Crossings`.

| Statement | Content |
|---|---|
| `reconstruction_counterexample` | Two actual simple graphs satisfying `IsTree`, both of order 30, with no isomorphism, identical global counts and one vertex bijection preserving all local polynomial evaluations |
| `subtree_realization` | Constructive existence for every integer polynomial difference divisible by the cube of the variable. [TwinGap](Crossings/Twins.lean) includes equal order, matching rooted polynomials and degree bounds. |
| `tree_reliability` | Exact factorization of the reliability difference for an arbitrary integer polynomial |
| `tree_prescribe` | Prescribed rational zeros and sign of the difference on the open interval |
| `tree_exactly` | A bijection from the first k indices to all interior intersections for matched trees, for every natural k |
| `realize`, `realize_reliability`, `prescribe`, `exactly` | Corresponding existence theorems for graphs, including a separate path and universal-vertex construction |

The [underlying definitions](Crossings/Basic.lean) count connected induced vertex sets using the Mathlib graph library. [Rooted counts](Crossings/BridgeCount.lean) and [reliability](Crossings/Reliability.lean) are finite sums over subsets. The 30-vertex [nonisomorphism proof](Crossings/Noniso.lean) compares degree patterns using kernel reduction. The [vertex bijection](Crossings/Deck.lean) is independent of the polynomial evaluation point.

The exponential estimates, extension of the reconstruction example to all orders at least 30, necessity of the first three zero coefficients, algebraic conjugacy classification and interpretations in terms of multiplicity are proved in the notes. These have no separate Lean statements here.

<a name="checking-the-proofs"></a>

## Checking crossings and reconstruction

The build uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory, with elan installed, run the following in a POSIX shell. On a fresh installation the cache step fetches Mathlib artifacts.

```sh
lake exe cache get
lake build Crossings
lake env leanexport Crossings -- \
  Crossings.realize Crossings.realize_reliability \
  Crossings.prescribe Crossings.exactly \
  Crossings.subtree_realization Crossings.tree_reliability \
  Crossings.tree_prescribe Crossings.tree_exactly \
  Crossings.reconstruction_counterexample > .lake/cross.export
lake env leanchecker --from-export .lake/cross.export
```

The clean build and replay used a fresh project copy with the pinned dependencies already cached. The build completed without warnings. Every axiom report listed exactly `propext`, `Classical.choice` and `Quot.sound`. The default Lean kernel accepted the exported dependency closure.

## Independent arithmetic checks

Run `python verify.py` with Python 3.7 or later. There are no third-party dependencies. The script checks the reconstruction examples from 30 through 50 vertices, enumerates unlabelled rooted trees through order 12, checks 32 pairs of rooted branches, constructs sample polynomial differences and enumerates the six-vertex graph product in the prior-work note. These are complementary finite checks.

For the 30-vertex pair, each tree has 131,175 nonempty subtrees and 13 different local vectors among its 30 vertices. The script compares each coefficient with multiplicity and checks nonisomorphism by canonical rooted encodings.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
