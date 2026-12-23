# The positive integral transfer of the circle deficit in Lean

**Vincent Zhu** · Research direction · Proof supplement 2 · 23 December 2026

[`LegendreDeficit.all_node`](AstraLive/Solution.lean) formalizes the transfer in equations (5) and (6) of the [Gauss–Legendre note](https://github.com/vzhu08/math-results/blob/5e73094a294451772ffee1d289c3ccb4a7d3238f/results/legendre-bounds/README.md).

For a probability measure and an almost-everywhere positive real random variable $R$, suppose the following integral representation is integrable for each $0<v\le1$:

$$
B(v)=\mathbb E\frac{vR}{v+R}.
$$

If $B(1)<K$, then $0<B(v)\le B(1)<K$ on this same interval. Strict integral positivity follows from almost-everywhere full support under the probability measure. Monotonicity between $v$ and 1 follows pointwise by clearing positive denominators and using $v R^2\le R^2$.

The theorem assumes the representation, integrability and center estimate. The special-function identity and the identification of the circle deficit with Gauss weights remain steps of the written argument.

## Check the proof

Use Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml).

From the package directory run:

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the theorem and its axioms. The pinned Comparator matched the statement and accepted the exported proof, whose axioms are `propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. Codex prepared the formal statement and GPT-6.3 Astra generated the proof. The [Apache 2.0 license](LICENSE) applies to this standalone proof package. See the [citation metadata](CITATION.cff).
