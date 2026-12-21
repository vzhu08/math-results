# How fast do group counts become normal?

**Vincent Zhu** · Research direction · 14 December 2026

Suppose each observation brings a set of at most $B$ labels. The
observations are iid, and the number of observations is fixed or
independently Poisson. The labels inside one observation can be
arbitrarily dependent. The law can change with the sample size.

Write $S$ for the number of distinct labels seen and $\sigma$ for
its standard deviation. For $\sigma>0$ the [normal approximation](RATE.md)
has Kolmogorov error at most

$$
 C B^2/\sigma
$$

with an absolute constant. For fixed $B$ this order in $\sigma$ is
best possible. The estimate covers vertex counts from iid edges and
allows variance much smaller than the mean. We believe this rate
in the group model is new. See the [dated comparison](../../PRIOR-WORK.md#group-occupancy-rates)
for the existing central limit theorem and the question of a rate.

The proof starts by excluding complex zeros, one label at a time.
To control the size of the logarithm we use even powers of a
covariance matrix. These pay for fluctuations due to repeated
discoveries even when the linear variance vanishes.

## Further results

- [Vacancy polynomials](ZERO.md) have a zero-free polydisc of
  order $1/B$, including for independent rows with different laws.
- [Small frequencies](FREQUENCIES.md) include labels observed exactly
  once and signed combinations. A lower bound beyond first order
  handles the lack of monotonicity.
- [Joint approximation](JOINT.md) bounds convex-set error for the
  vector of distinct and first $r$ frequency counts by $C_{B,r}/\tau$,
  where $\tau$ is the smallest directional standard deviation.
  It applies on projections with positive definite covariance.
- [Local vertex counts](PARITY.md) have a parity correction for
  fixed laws with bounded components after removal of finitely many
  vertices. Even span one permits two different central weights.
  A [quantitative extension](ACTIVE.md) applies to bounded components
  at sampling scale, including some infinite connected supports.
- [A separate martingale estimate](MARTINGALE.md) gives a rate for
  general sums of bounded scores when each independent input is used
  a bounded number of times. Its bound depends on the sum of the
  individual variances.

## Verification

These are proposed written proofs without independent peer review.
From this directory with Python 3.12 and the pinned Lean setup run

```sh
python3 -B check_groups.py
python3 -B check_frequencies.py
python3 -B check_joint.py
sh check-lean.sh
```

The [one-row contraction](Tilt.lean) and the
[finite vacancy theorem](finite-disk/README.md) have separate Lean
proofs. In `finite-disk`, run `lake build Check` to verify the full
finite induction, including the closed polydisc and the tilted ratio
in [(1)](ZERO.md). The countable and Poisson extensions and the
normal approximation results remain written.

The [group tests](check_groups.py) check 5,120 complex ratios and
614 variance orders. The [frequency tests](check_frequencies.py)
compare 768 exact fixed-size calculations and use floating point
for the corresponding Poisson expansions. The [projection tests](check_joint.py)
give 15,291 exact basis comparisons and 2,464 numerical checks on
the small- and large-intensity estimates. These are finite checks.

Vincent Zhu directed the research. OpenAI's Astra model developed
and checked the arguments, compared prior work, wrote the notes
and performed the computations and formal verification.
