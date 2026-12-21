# A Poisson test for marked counts with bounded hit mean

**Vincent Zhu** · Research direction · 21 December 2026 · Proof supplement 1

[SparseHits.truncation_real](AstraLive/RealCriterion.lean) proves both
directions of Corollary 2.1 of the [paper](../paper.pdf). Each entry
hits when all the independent Bernoulli inputs in its support succeed.
On a hit it contributes a positive integer mark to the total $T$.
The [joint law](AstraLive/Marks.lean) permits dependent marks. The
bound on the mean applies to the **number of hits**. The marks need
no moment bound.

Assume a uniform bound on support sizes, a uniform bound on the sum of
hit probabilities and a maximum hit probability tending to zero. For a
real cutoff $L$, [retain an entry](AstraLive/RealCut.lean) if every
nonempty subset $S$ of its support passes the test

$$
\sum_{f\supseteq S} q_f \le L p_S.
$$

Here $q_f$ is the probability that entry $f$ hits, the sum uses the
original list, and $p_S$ is the probability that all inputs in $S$
succeed. Write $H_L$ for the unmarked count of retained hits and $B_L$
for the number of these hits with mark greater than one.

For fixed $\lambda\ge 0$, the mass at every nonnegative integer $k$
converges to $e^{-\lambda}\lambda^k/k!$ if and only if

$$
|\mathbb E H_L-\lambda|+|\operatorname{Var} H_L-\lambda|+\mathbb E B_L
$$

is eventually below every positive tolerance. First choose the
tolerance. For every sufficiently large real $L$, the bound must hold
for all sufficiently large instances, with the instance threshold
allowed to depend on $L$.

The proof combines the [threshold estimates](AstraLive/Threshold.lean),
[Poisson recurrence bounds](AstraLive/Balance.lean) and
[comparison with the marked count](AstraLive/Comparison.lean).
It passes from [integer cutoffs](AstraLive/Criterion.lean) to real ones
by interpolating the mean, the raw second moment and the expected number
of retained hits with mark above one. The variance need not be monotone.

Corollary 2.2, the two-pass theorem without a mean bound, quantitative
rates, subgroup constraints and labeled approximation remain written.

## Check the proof

Run these commands in this directory with Lean 4.36.0 and the
[pinned Mathlib revision](lakefile.toml).

```sh
lake build Check
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the five checked declarations in
`SparseHits` and their axiom lists. Each passed statement comparison
and kernel replay with only `propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents wrote and checked
the Lean proofs. The [Apache 2.0 license](LICENSE) applies to this proof
package.
