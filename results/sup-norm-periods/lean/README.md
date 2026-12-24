# Lean proof of the sharp real sup-norm period bound

Vincent Zhu directed the research. OpenAI Codex developed the written argument and formalized these statements.

Run the following from this directory with Lean 4.36.0 and the dependencies pinned in lake-manifest.json.

```sh
lake exe cache get
lake build Check
```

The combined module AstraLive.Solution exposes three declarations from the [public result](../README.md):

- [SupPeriods.period_full](AstraLive/PeriodBound.lean) bounds the minimal period by two to the power n for a nonexpansive self-map of an arbitrary subset of real n-space with the sup norm.
- [SupPeriods.sharp_full](AstraLive/Sharp.lean) attains that period on the whole space in each dimension.
- [SupPeriods.signs_full](AstraLive/Signs.lean) gives separating signs for an injective finite abelian labelling with translation-invariant sup distances.

Each declaration was compared against its frozen statement with the pinned Comparator. Check.lean reports the types and axioms. The Lean package covers the three declarations listed above. It contains no manuscript or ternary proof supplement.
