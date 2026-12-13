# Verification of Asymmetry in separating words

[Main note](README.md) · [Entry module](Gap.lean) · [Replay script](check-lean.sh)

The exponential lower bound for nondeterministic automata is formalized. Stronger rates, word lengths and deterministic reversal are separate written arguments.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Gap.exponential`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
