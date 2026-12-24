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

## Stretching for a transitive action

[SupPeriods.action_full](AstraLive/Action.lean) takes an injective real-coordinate labelling of a finite set and a transitive abelian action by sup-norm isometries. It supplies one sign assignment that works for every positive displacement. Each distinct pair gains twice the displacement in distance, the action remains isometric, and each triangle on distinct points becomes strict. The theorem also gives the cardinality bound, including the empty set and dimension zero.

The declaration is exposed by AstraLive.Action. The original AstraLive.Solution module still exposes the three declarations in the first supplement.
