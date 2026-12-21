# A zero-free polydisc for finite vacancy polynomials

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

[Vacancy.zero_free](AstraLive/Solution.lean) proves the finite statement
and inequality (1) of [the vacancy note](../ZERO.md). Each independent
row selects at most $B$ labels, with $B\ge 1$. The law may vary from row
to row and the labels within a row may be dependent. For every finite
set $J$ and complex weights $|w_j|\le 1/(100B)$, the polynomial $Z_J$
is nonzero, including on the boundary. For $i$ outside $J$, the absolute
value of its tilted vacancy ratio is at most
$\prod_t (1-\Pr(i\in R_t)/2)$.

The [finite model](AstraLive/Model.lean) averages over each row's outcomes
and removes the labels it hits. The remaining labels contribute the
factors $1+w_j$. To form the numerator for $i$, the proof gives zero
weight to each outcome hitting $i$, without renormalizing. This works
even when a vacancy is impossible. The [row estimate](AstraLive/Contract.lean)
and [deletion estimate](AstraLive/Delete.lean) drive the induction on
the size of $J$.

The countable alphabet extension, the limit for a Poisson number of
rows and the normal approximation remain written arguments.

## Check the proof

Run these commands in this directory with Lean 4.36.0 and the
[pinned Mathlib revision](lakefile.toml).

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the statement and its axioms.
Statement comparison and kernel replay passed with only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents wrote and checked
the Lean proof. The [Apache 2.0 license](LICENSE) applies to this proof
package.
