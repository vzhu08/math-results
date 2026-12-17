# Uniform Eulerian orientation bound in Lean

Vincent Zhu directed the research. OpenAI Codex developed and formalized
the proof. This project contains the 64 proof modules for the numerical
bound in equation (1) of the [orientation note](https://github.com/vzhu08/math-results/blob/5e73094a294451772ffee1d289c3ccb4a7d3238f/results/eulerian-orientations/CONJECTURE-A.md).
It strengthens [Srimani, Verstraete and Yang, Conjecture A](https://arxiv.org/pdf/2611.29726v1#page=4).

For every fixed even $d\ge4$ and every $\varepsilon>0$ there is one
threshold $N(d,\varepsilon)$ such that for every $n\ge N$ and every
$d$-regular pseudograph on $n$ vertices,

$$
\frac{\#\{\text{Eulerian orientations}\}}
     {\left(\binom d{d/2}/2^{d/2}\right)^n}
\ge (1-\varepsilon)e^{-\gamma/2}
\sqrt{\frac{\pi d n}{4\log_{d-1}n}}.
$$

[PortField.uniform](AstraLive/Solution.lean) quantifies over a vertex type
and a fixed-point-free involution on the $d$ numbered ports at each vertex.
The involution pairs the ports across the graph. Its two-element orbits
distinguish parallel edges. An orientation assigns opposite Boolean values
to paired ports, with exactly $d/2$ true ports at each vertex. A loop has
two directions. There are no connectivity, girth or expansion assumptions.
The theorem leaves the packing refinement and the sharp universal
coefficient separate.

## Build

Use Lean 4.36.0. The manifest pins Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory in Bash run

```sh
lake exe cache get $(sed -n 's/^import \(Mathlib\.[a-zA-Z0-9_.]*\).*/\1/p' AstraLive/*.lean | sort -u)
lake build Check
```

[Check.lean](Check.lean) prints the theorem and its axiom dependencies.
The allowed list is `propext`, `Classical.choice`, `Quot.sound`.
Run `sha256sum -c SHA256SUMS` to check the bytes of the proof modules.
Keep the original line endings when copying the source.
