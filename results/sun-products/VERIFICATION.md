# Verifying the adjacent-product results

Vincent Zhu (research direction) and OpenAI Codex (mathematics and verification) · 13 December 2026 · Version 1

## Computation

Run the following with Python 3.7 or later and assertions enabled.

~~~sh
python -B check.py --limit 15
~~~

[The checker](check.py) enumerates by subset and final entry. For orders 9 through 15 it checks every endpoint spectrum, including the induction bases 9 and 10 in [the proof](README.md). It checks the free intervals from 6 and both specified power-of-two tests from 5. It then certifies the binary digits by cubing consecutive integers. The maximum constant runs in the three two-million-bit strings have lengths 21, 24 and 24. The expected last line is `No exceptional binary blocks for k = 3 through 1000000`. The [arithmetic argument](POWERS.md) explains how this covers all orders up to the stated bound.

## Lean

[The definitions](AstraLive/Model.lean) use a list of integers permuting 1 through $`n-1`$ between 0 and $`n`$. The first product vanishes, giving exactly the required score for a permutation ending in $`n`$. For each $`n\ge2`$, [the proof](AstraLive/Solution.lean) establishes two statements.

* `AdjProducts.score_bounds` bounds six times the score between $`n^3-n+6\lfloor n/2\rfloor`$ and $`2(n^3-n)`$ inclusive.
* `AdjProducts.power_unique` shows that if two such permutations realize powers of two, their nonnegative integer exponents agree.

The remaining spectrum argument, existence, number theory, other endpoints and the computations are outside those Lean statements. Separate AI sessions reviewed the reasoning and contributed to the Lean draft and its repair. There has been no peer review.

From this directory with [elan](https://github.com/leanprover/elan) installed, run

~~~sh
lake exe cache get
sh check-lean.sh
~~~

The [entry module](AstraLive.lean) prints the axioms. The [script](check-lean.sh) exports the proofs and invokes the kernel checker. With Lean 4.36.0 and Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, expect `Lean default kernel accepts the solution`. The only axioms for each theorem are `propext`, `Classical.choice` and `Quot.sound`. Module import warnings are expected with this pin.
