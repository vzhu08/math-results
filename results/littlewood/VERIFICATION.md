# Verification of Function-field Littlewood exceptional sets

[Main note](README.md) · [Entry module](Littlewood.lean) · [Replay script](check-lean.sh)

A corollary of Badziahin, Pavlenkov and Zorin. The infinite dimension and measure statements are formalized. The exact gauges for compact families are on paper.

Fetch the upstream modules separately with Python 3.9 or later. The fetcher verifies 68 source files against the pinned hashes. See the [upstream credits](README.md#formalization).

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
python3 fetch.py
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Littlewood.infinite_dimension`
- `Littlewood.infinite_measure`
- `Littlewood.positive`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
