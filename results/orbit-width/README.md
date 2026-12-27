# Orbit cycles and the width of exact catalysts for abelian p-extensions

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

The setting is exact catalysis of multiplication tensors of a number-field order of degree $d\ge2$. The catalyst returns exactly, and the three maps have a common denominator $D$. The norm $m$ is positive and coprime to the splitting multiplier $H$, with $HU$ dividing $D$ and $U$ as in the source model. A prime is concentrated when exactly one embedding contributes positive valuation, and it has positive deficit when its valuation in the norm exceeds three times its valuation in $D$.

## Exact elementary abelian width at positive deficit

[Prior work](../../PRIOR-WORK.md#orbit-width-exact-elementary-width)

For a regular elementary abelian group of order $d$, any concentrated prime with positive deficit forces exact catalyst width $(d^2+p)/(p+1)$, also the minimum at each site.

## Exact width at a tight prime

[Prior work](../../PRIOR-WORK.md#orbit-width-tight-width)

For a regular abelian $p$-group of degree $d$ and exponent $M$, put $b=d/M$. At a concentrated tight prime with $d\delta=e$, the exact width is $C(d,b)=d(pb^2+1)/((p+1)b)$. Each site attains the same effective dimension.

## One heavy orbit cycle

[Prior work](../../PRIOR-WORK.md#orbit-width-one-cycle)

The exact width and minimum effective dimension at each site equal the least sum of orbit sizes along one admissible heavy orbit cycle. A cycle of length at most $d^2$ suffices.

## Uniform elementary abelian bounds

[Prior work](../../PRIOR-WORK.md#orbit-width-uniform-order)

For elementary abelian actions at any concentrated positive deficit, the earlier bound $d^2/(1000p)\le\mu(D)\le(d^2+p)/(p+1)$ also follows from Corollary 6.3. Theorem 1.2 gives the exact value.

## The subgroup flag construction

[Prior work](../../PRIOR-WORK.md#orbit-width-flag-upper)

For any admissible denominator in an abelian $p$-extension, the subgroup flag construction attains the cost $C(d,b)$.

## An integer divisibility constraint

[Prior work](../../PRIOR-WORK.md#orbit-width-integer-clock)

If there is positive drift with one coordinate correction per step, equal total sums at the endpoints and level multiplicities divisible by $h_i$, a single integer $a$ satisfies $h_i\mid a-i$ at each step.

## Crossing-level cost bound

[Prior work](../../PRIOR-WORK.md#orbit-width-moving-threshold)

If an admissible cycle has length $L$ and maximum stabilizer order $a$, its cost divided by $d$ is at least $F(a)+(L-a)/a$, with $F(a)=(pa^2+1)/((p+1)a)$. This yields exactness at rank two.

## Balanced turns and slack

[Prior work](../../PRIOR-WORK.md#orbit-width-turn-balance)

If all $p$-fold repeats of individual lifts balance, the cycle costs at least $C(d,b)$. A cheaper cycle has the necessary length and deficit restrictions stated in the paper.

## Bounds with small denominator slack

[Prior work](../../PRIOR-WORK.md#orbit-width-deficit-interpolation)

Put $c=d\delta/e$. The lower bound for a cycle of length $L$ is $dL(1+c(F(a)-1))/a$. The tight width formula holds for $b>1$ and $e/\delta<d(b+1)/(b-1)$.

## A finite bound for blocked translations

[Prior work](../../PRIOR-WORK.md#orbit-width-blocked-translations)

On the stated intervals whose reciprocal stabilizer sum before the last step is below $1/2$, a fixed possible displacement forces at most $\max(1,2s)$ starting translations to hit a designated label, where $s$ is the span dimension.

## A rank bound for blocked translations

[Prior work](../../PRIOR-WORK.md#orbit-width-rank-induction)

For $N$ blocks of total span dimension at most $R$, the number of blocked starting translations at fixed total displacement is at most $384(1-32/(R+64))N+2R\,2^{\lfloor R/2\rfloor}$.

## A lower bound for annihilator degree

[Prior work](../../PRIOR-WORK.md#orbit-width-polynomial-carries)

In the characteristic-$p$ truncated algebra of equation (14), a nonzero homogeneous annihilator of the product of all variables has degree at least $F(m)-W$, where $F(m)=\sum_{j=1}^m 1/\gcd(j,m)$ and $W=\sum_i 1/h_i$. The positive $p$-powers $h_i$ divide $m$. The algebra imposes $y_0^m=0$ and ties each later $h_i$-th power to the preceding variable's $h_i$-th power.

## Evidence and reproduction

The arithmetic width, realization and rank-induction results have written proofs. The finite Lean packages below were checked independently under Lean 4.36.0 with standard axioms. Each package states its precise hypotheses.

| Lean declaration | Checked scope |
|---|---|
| [OrbitWidth.moving](lean/moving/README.md) | Equivariant moving-slot bijection and target injectivity |
| [OrbitWidth.clock](lean/clock/README.md) | Divisibility from coordinate drift and level multiplicities |
| [OrbitWidth.charges](lean/charges/README.md) | Finite prime-power gcd charges |
| [OrbitWidth.flag](lean/flag/README.md) | Finite label wrap and aligned-block invariance |
| [OrbitWidth.threshold](lean/threshold/README.md) | Reciprocal bound for a path with one-sided unit drops |
| [OrbitWidth.prefix](lean/prefix/README.md) | Conditional averaging bound for prefix events |
| [OrbitWidth.blocked](lean/blocked/README.md) | Strict half counting under the given probability bounds |
| [OrbitWidth.amplify](lean/amplify/README.md) | Covered-weight bound under three stated estimates |
| [OrbitWidth.carry](lean/carry/README.md) | Reciprocal-gcd bound with divisible upward endpoints and controlled overshoots |
| [OrbitWidth.indicator_loss](lean/indicator_loss/README.md) | Numerical loss bound under the stated size relation |

[Orbit examples](orbit_examples.py), [displacement checks](displacements.py) and [carry checks](carry_checks.py) reproduce the finite diagnostics with the Python standard library.

## Attribution

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments and formalized the finite components. Separate AI reviewers checked the written arguments. The paper credits [Chunqing Liu and Chuyu Liu](https://hexagonmath.org/pdf/2612.07845v1) for the arithmetic matching and descent framework and the earlier special cases.
