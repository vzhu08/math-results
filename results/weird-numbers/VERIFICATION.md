# Verification of Weird numbers with two odd primes

[Main note](README.md) · [Entry module](Iannucci.lean) · [Replay script](check-lean.sh)

The formal result is a corollary of earlier work by Yi Yu with further arguments. The counting and sieve notes are separate contributions.

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds the project and sends the following declarations, with their dependencies, to the default kernel.

- `Iannucci.reduction`
- `Iannucci.quotient_sq`
- `Iannucci.strong`
- `Iannucci.conjecture_six`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
