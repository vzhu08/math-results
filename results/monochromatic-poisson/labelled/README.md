# A Poisson upper bound for monochromatic hyperedges

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

[Colour.labelled](AstraLive/Labelled.lean) proves the upper bound in
Section 2 of the [paper](../paper.pdf). Color a finite vertex set
independently and uniformly with $c\ge2$ colors. Index a finite family
of edges $E_i$ of sizes from $2$ to $R$. The formal model allows
different indices to name the same set.

Let $X_i$ indicate that $E_i$ is monochromatic, and let the $Y_i$ be
independent Poisson variables with means $q_i=c^{1-|E_i|}$. For
**every** event $A\subseteq\mathbb N^I$, including events that allow
counts above one,

$$
|\Pr(X\in A)-\Pr(Y\in A)|
\le W+3V+\sqrt{2}\,D\sqrt{\binom R2\left(W+\frac{V}{c-1}\right)}.
$$

Here $W=\sum_i q_i^2$ and $D=\sum_i |E_i|q_i$. In the
[overlap sum](AstraLive/ColourModel.lean) $V$, each ordered pair of
distinct indices sharing $j\ge2$ vertices contributes
$q_i q_\ell(c^{j-1}-1)$, where $\ell$ is the second index.
All other pairs contribute zero. This formula defines $V$ in Lean.

If $\sum_i q_i\le M$, [Colour.bounded](AstraLive/Bounded.lean) bounds
the same error by $C(V+\eta)$, where

$$
C=M+3+\sqrt{2}\,R M\sqrt{\binom R2(M+1)}.
$$

The rate $\eta$ is $1/\sqrt{c}$ when some edge has size two and
$1/c$ otherwise.

The proof [replaces one indicator at a time](AstraLive/PalmBound.lean).
To force an edge to be monochromatic, it
[keeps the color of one vertex](AstraLive/Paint.lean) and copies it to
the rest of that edge. [Choosing the vertex](AstraLive/Anchor.lean)
with the largest incident weight controls pairs meeting at one vertex.
The [event comparison](AstraLive/Events.lean) uses the full product
Poisson law.

The variance identity for $V$, the converse from the probability of no
hits, the two-pass criterion and the sharp graph rates remain written.

## Check the proof

Run both commands here using Lean 4.36.0 and the
[pinned Mathlib revision](lakefile.toml).

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints eight declarations. Each passed
statement comparison and kernel replay with only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents wrote and checked
the Lean proofs. The [Apache 2.0 license](LICENSE) applies to this proof
package.
