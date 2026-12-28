# Minimal-time nonnegative controls at both ends of a heated interval

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

Consider the heat equation on the unit interval with independent nonnegative Dirichlet controls at both ends. The real $L^2(0,1)$ initial state is distinct as an $L^2$ class from the positive constant target $c$. The paper uses the endpoint-inclusive sine-moment terminal trace and imposes no state constraint. The minimal time is the infimum over pairs of nonnegative $L^1$ controls.

## Atomicity and the terminal mass law

At this positive infimum, a pair of finite nonnegative measures attains the target. For each endpoint there is a common support certificate carrying that component of every attaining pair. Each support is finite away from the terminal time, and each measure has infinitely many impulses accumulating only there, with no terminal atom. The mass at either end in the last $h$ units of time is $ch+o(h)$.

[Lean theorem](lean/AstraLive/Atomic.lean) · [Dated comparison](../../PRIOR-WORK.md#atomicity-of-two-ended-heat-controls)

## Uniqueness of the attaining pair

Exactly one ordered pair of nonnegative measure controls reaches the target at the minimal time. If the initial state is reflection symmetric, the two endpoint measures agree.

[Lean theorem](lean/AstraLive/Unique.lean) · [Dated comparison](../../PRIOR-WORK.md#uniqueness-of-two-ended-heat-controls)

## Evidence and prior work

The paper answers the two-end questions in §6 of [Lohéac, Trélat and Zuazua (2017)](https://www.ljll.fr/trelat/fichiers/LoheacTrelatZuazua_M3AS2017.pdf#page=54). In [Lohéac's 2021 author manuscript](https://hal.science/hal-02613883v2), Theorem 1 proves existence of a scalar one-end impulsive minimizer and uniqueness within the purely impulsive class. Section 5 leaves open excluding diffuse scalar optimizers in the broader setting. The comparisons here use the complete HAL author manuscript and the publisher's abstract for the [journal article](https://doi.org/10.1007/s10013-021-00497-5).

The [Lean package](lean/README.md) proves the precise spectral versions of both theorems. Vincent Zhu directed the research. OpenAI Codex developed and checked the proof, drafted the paper and formalized the two results.
