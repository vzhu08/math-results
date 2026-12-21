# Rare counts with limited input reuse

**Vincent Zhu** · Research direction · 14 December 2026

## Limit law

Consider indicators of arbitrary events of independent inputs. Each input
may be used by at most $k$ of the indicators. If $k$ stays fixed, the
largest event probability tends to zero and the total mean stays bounded,
**every count limit is compound Poisson with jumps of size at most $k$**.
Equivalently the limit is a sum of independent Poisson variables weighted
by integers from one to $k$. Every such law occurs. There is a version
for a fixed finite set of marks.

For example take one event at each vertex of a random graph with independent
edges. Each event may inspect all incident edges. Two events can therefore
interact at every pair of vertices. Only single and double jumps can
survive in the limit.

The [proof](READ-K.md) and a [recursive refinement](SPLIT.md) give
the sharp asymptotic $1/e$ for exactly one event as an upper bound
even with no bound on the mean. If $L$ is the logarithm of the
reciprocal of the largest probability, the range includes
$\log k=o(\sqrt{L/\log L})$. In that range every tight count limit
is compound Poisson.
This is a partial answer to [Jeff Kahn's conjecture](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122).
The general increasing-event problem remains open. Compare the different
[assumption on pivots](../rare-events/README.md).

We believe the limit classification and growing-reuse estimate are new.
See the [dated prior-work comparison](../../PRIOR-WORK.md#limits-under-bounded-reuse).
These are proposed written proofs without independent peer review.

## Related results

- [The full indicator vector for two uses](READ-TWO.md) has a total
  variation approximation by independent singleton and pair arrivals.
  The error is bounded by a power of the largest event probability.
- [Strong FKG at equality](EQUALITY.md) gives a separate criterion
  for the sharp exactly-one curve based on disjoint projections.
  It rules out three occupied branches at finite-product equality.

## Verification

From this directory run

```sh
python3 -B check_projection.py
python3 -B check_read_two.py
sh check-lean.sh
```

The [projection checks](check_projection.py) give 12,240 exact comparisons,
including 121 setups with changing neighborhoods. The [vector checks](check_read_two.py)
test Walsh expansions and matching terms on 67,732 configurations and
248 subsets, including 10 negative pairs.

[Lean](Projection.lean) checks the finite sum estimate in the projection
argument. Its hypotheses include the row estimate from deleting the users
of one input and the column estimate from orthogonality. The proof passed
statement comparison and local kernel replay with Lean 4.36.0 and
[pinned mathlib](lakefile.toml).

A [separate Lean package](finite-blocks/README.md) proves (2)–(4)
of the [bounded reuse note](READ-K.md) on finite alphabets. Run
`lake build Check` in `finite-blocks` for the projection and variance
bounds and one adaptive split with the original $2^k$ factor.
The measurable extension, improved polynomial bound, iteration and
limit theorems remain written.

Vincent Zhu directed the research. OpenAI's Astra model developed the
arguments, reviewed prior work, wrote the notes and performed the
computations and formal verification.
