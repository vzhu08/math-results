# Projection and splitting with bounded input reuse

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

This package verifies equations (2), (3) and (4) of the
[bounded reuse note](../READ-K.md) for independent inputs on finite
alphabets. Each coordinate may be used by at most $k$ functions.
A function may use arbitrarily many coordinates. The indicators need
no monotonicity. In the [product model](AstraLive/ProductModel.lean),
zero-probability atoms allow different alphabets to share a finite type.

## Three finite estimates

* **(2)** [ReadK.projected_pgf](AstraLive/Projection.lean) bounds the
  variance of the projection of $z^N$ onto any set of input coordinates.
  The bound is $2^k$ times the sum of the second moments of the projected
  hit probabilities. Each indicator contributes a factor of $z$ on a
  hit and one otherwise, including at $z=0$.
* **(3)** [ReadK.reuse_variance](AstraLive/Variance.lean) bounds the
  variance of a sum of local real functions by $k$ times the sum of
  their variances.
* **(4)** [ReadK.split](AstraLive/Split.lean) compares the generating
  function of the total count with the product of the generating
  functions of two selected counts. The [first block](AstraLive/BlockModel.lean)
  determines the conditional probabilities $q_i$. A label is rare
  for $q_i\le\delta$ and frequent for $q_i\ge\tau$.

For (4) let each original mean be at most $\alpha$ and their sum at
most $M$, where $0\le\alpha<\delta<\tau<1$. Let $m_0$ be the expected
number of hits with $\delta<q_i<\tau$. For $0\le z\le1$, the absolute
error in the comparison is at most

$$
m_0+\sqrt{2^k\delta M}
+\sqrt{2^k M\bigl(\delta+k\alpha/\tau+k\sqrt{\delta/\tau}\bigr)}.
$$

The [earlier energy lemma](../Projection.lean) remains separate.
These checks cover one finite splitting step. The extension to
measurable events, the polynomial improvement to the dependence on $k$,
iteration and the asymptotic classification remain written arguments.

## Check the proof

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).
Run both commands in this directory.

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the three estimates and seven supporting
declarations. All ten passed statement comparison and kernel replay with
only `propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents wrote and checked
the Lean proofs. The [Apache 2.0 license](LICENSE) applies to this proof
package.
