# Inverting vertex sampling in Lean

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

This package formalizes the sampling argument in
[Sections 1 and 2 of the paper](https://github.com/vzhu08/math-results/blob/0b04c9047006d5abbe20ca015dd0dfda74019327/results/graphex-sampling/paper.pdf).
Its main application is a one-time convergence test for unlabelled
graph laws. The input includes a specified limiting family of laws.

## Reproduce the checks

With Lean 4.36.0, run these commands in the directory containing
[lakefile.toml](lakefile.toml). The [manifest](lake-manifest.json)
pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its
dependencies.

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints ten types and their axiom lists.
The pinned Comparator and Lean kernel checked all ten declarations.
A separate build and import of this package reproduced those types.
Each uses only `propext`, `Classical.choice` and `Quot.sound`.

## From one window to every window

[Model.lean](AstraLive/Model.lean) represents a finite hypergraph by
a finite set of edges. Vertices are their union. Laws exclude empty
edges and allow the empty graph. A singleton edge represents a loop.
The kernel sums over subsets of the vertices, keeping exactly the
edges inside the selected subset. This removes isolates automatically.

In [Laws.lean](AstraLive/Laws.lean), `Family` requires a graph law
at each positive time with edge sizes at most two. For $0<s\le t$,
sampling the time-$t$ law with probability $s/t$ must give the
time-$s$ law. Convergence at time $s$ then gives convergence at
earlier times by sampling and at later times by inversion.

The table lists declarations in the `VertexSample` namespace.

| Declaration | Checked conclusion |
|---|---|
| [one_time_discrete](AstraLive/Distribution.lean) | Convergence of the probability of each isomorphism class at one fixed positive time is equivalent to such convergence at every positive time. |
| [one_time](AstraLive/Solution.lean) | The same equivalence holds in total variation. |
| [window_events](AstraLive/Distribution.lean) | At each fixed positive time, errors tend to zero uniformly over invariant tests with values in $[0,1]$. |
| [discrete_tv](AstraLive/Distribution.lean) | For convergence to a law, convergence on each isomorphism class is equivalent to total variation convergence. |
| [weights_law](AstraLive/Weights.lean) | Nonnegative weights summing to one on valid finite representatives define a law. |

The window estimate covers conditional event probabilities from
a common labelling rule when these depend only on the isomorphism
class. The proof assumes the sampling restriction. The construction
of the graphex process and random labels, and the derivation of this
rule for that process, are outside the formalization. See
[Janson, equation (2.3)](https://arxiv.org/pdf/1702.06389#page=5)
and [Theorem 3.1](https://arxiv.org/pdf/1702.06389#page=7).

## Inversion at a known sampling probability

Fix $0<p\le1$. Rank means maximum edge size. A law acts on bounded
tests invariant under permutations of the vertex labels. Equality
of laws means agreement on these tests. The supremum of the
discrepancies for tests bounded by one in absolute value is twice
the usual total variation distance.

| Declaration in [Solution.lean](AstraLive/Solution.lean) | Checked conclusion |
|---|---|
| `maps_laws` | Sampling preserves the class of laws of rank at most $r$. |
| `embedding` | Under a common rank bound, convergence of inputs is equivalent to convergence of their samples to the sample of the specified limit. |
| `closed_image` | If the samples under that bound converge to any law, the inputs converge to a law with that bound whose sample is the given limit. |
| `injective` | Equality of sampled laws implies equality of inputs even without a common rank bound. |
| `rank_criterion` | Given convergence to the sample of a specified law, input convergence is equivalent to tightness of the maximum edge sizes. |

[Exposure](AstraLive/Exposure.lean) bounds the signed inverse for a
short sampling step on tests supported on graphs of bounded order.
[Iteration](AstraLive/Iteration.lean) composes these steps.
[Truncation](AstraLive/Unbounded.lean) removes the common rank bound.
The paper's sharp damping bound, quantitative stability rates and jump
sequence results have written proofs.

## Credits and license

Vincent Zhu directed the research. OpenAI GPT-6.3 Astra developed and
reviewed the Lean proofs. The [Apache License 2.0](LICENSE) applies
to this standalone proof package only. The paper and external
dependencies retain their own terms.
