# Verification of Finite Pierce expansions

[Main note](README.md) · [Entry module](Pierce.lean) · [Replay script](check-lean.sh)

Lean checks selected separation, transition and optimization steps. The final exponent depends on the written arguments and the cited estimates.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Pierce.five_starts`
- `Pierce.separated_of_moments`
- `Pierce.outer`
- `Pierce.inner`
- `Pierce.unoptimized`
- `Pierce.exceptional`
- `Pierce.beta_bounds`
- `Pierce.optimized`
- `Pierce.direction_outer`
- `Pierce.direction_margins`
- `Pierce.direction_regular`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
