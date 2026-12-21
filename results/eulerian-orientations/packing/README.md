# Weighted cycle packings and Eulerian orientations

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

[PortField.uniform_packing](AstraLive/Result.lean) proves equation (2)
of [the orientation note](../CONJECTURE-A.md). Fix an even degree
$d\ge4$ and $\varepsilon>0$. There is a single threshold
$N(d,\varepsilon)$ such that for every $n\ge N$ and every $d$-regular
pseudograph $G$ on $n$ vertices,

$$
\frac{\#\{\text{Eulerian orientations of }G\}}
     {\left(\binom{d}{d/2}/2^{d/2}\right)^n}
\ge (1-\varepsilon)e^{-\gamma/2}\sqrt{\frac{\pi d n}{2L}}\,P_n(G).
$$

Here $\gamma$ is Euler's constant, $L=\lfloor n^{1/10}\rfloor$ and
$M=\lceil(\log n)^2\rceil$. Sum over all sets of at most $M$
vertex-disjoint simple cycles of length at most $L$. Each cycle $C$
contributes a factor $(d-1)^{-|C|}$ to its set's weight. The sum
$P_n(G)$ includes the empty set with weight one.

## What the formal count measures

The [port pairing](AstraLive/Pairing.lean) distinguishes parallel
edges. Each loop has two orientations. A [packing](AstraLive/Edge.lean)
selects whole edges by a Boolean mask. Every vertex has zero or two
selected incidences. The minimal nonempty masks inside the selected
edges describe the individual cycles. A loop and a pair of parallel
edges are allowed, each counted once. Neither a starting vertex nor
a direction is chosen. The exponent uses the number of selected
vertices, which equals the number of selected edges.

The proof starts its scale induction [just beyond the length cutoff](AstraLive/CutPack.lean).
The [marked estimate](AstraLive/MarkPack.lean) carries the short cycles
through the first step. The [pressure bound](AstraLive/PressurePack.lean)
controls the cost of the packing weights, and the
[penalized estimate](AstraLive/LossPack.lean) enters the final comparison.

[Equation (1)](../uniform/README.md) has a separate proof package.
The further gain from very short cycles in the last paragraph of the
written proof and the greedy upper examples are outside this check.
The best universal coefficient remains open.

## Check the proof

Use Lean 4.36.0 with [Mathlib](lakefile.toml) at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory in Bash run

```sh
sha256sum -c SHA256SUMS
lake exe cache get $(sed -n 's/^import \(Mathlib\.[a-zA-Z0-9_.]*\).*/\1/p' AstraLive/*.lean | sort -u)
lake build Check
lake env lean Check.lean
```

Keep the original line endings of the 67 proof modules.
[Check.lean](Check.lean) prints the four declarations and their axiom
lists. Each passed statement comparison and kernel replay with only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents wrote and checked
the Lean proof. The [Apache 2.0 license](LICENSE) applies to this proof
package.
