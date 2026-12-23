# From node bounds to partial moments in Lean

**Vincent Zhu** · Research direction · Proof supplement 1 · 23 December 2026

[`LegendreMoment.partial_moment`](AstraLive/Solution.lean) formalizes the
finite sum in [Section 5 of the Gauss–Legendre note](https://github.com/vzhu08/math-results/blob/5e73094a294451772ffee1d289c3ccb4a7d3238f/results/legendre-bounds/README.md#5-nodes-and-partial-moments).
It applies to any nonempty sequence of intervals
$0\le b_0<b_1<\cdots<b_m=1$. Set $w_j=b_{j+1}-b_j$ and
$z_j=(b_j+b_{j+1})/2$ for $0\le j<m$.

If $z_j<x_j<Cz_j$ for every $j$, then

$$
1<\frac{2\sum_{j=0}^{m-1} x_jw_j}{1-b_0^2}<C.
$$

Indeed, $2z_jw_j=b_{j+1}^2-b_j^2$, so the sum of these terms is
$1-b_0^2>0$. Multiplying the strict bounds by $2w_j>0$ and summing gives
the result. Nonemptiness matters because the inequalities are strict.

For the suffix after index $i$ in the note, take $m=n-i$,
$b_j=\bar z_{i+j}$, use node $x_{i+j+1}$ at step $j$, and set
$C=\tan(h/2)/(h/2)$. This gives the partial moment bound in (3) when
$\bar z_i\ge0$. The analytic node estimates are assumptions of the Lean
theorem. Identifying these data with the quadrature rule and reflecting
negative starting points remain steps in the written proof.

## Check the proof

Use Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml).
From the package directory run

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the theorem and its axioms. The statement
matched the frozen challenge and the default Lean kernel accepted the
exported proof. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex prepared the formal
statement and GPT-6.3 Astra generated the proof. The [Apache 2.0 license](LICENSE)
applies to this proof package. See the [citation metadata](CITATION.cff).
