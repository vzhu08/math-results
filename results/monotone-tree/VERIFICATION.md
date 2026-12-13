# Survival bound for a tree with repeated edge labels

Vincent Zhu (research direction) and OpenAI Codex (construction, formal proof and checks) · v1 · 13 December 2026

Consider a complete binary tree, all leaves at the same depth $`l`$. Each edge carries an index. The labels along each path must be distinct. Different branches may share any labels consistent with that restriction. Sample the indicated coordinates independently with probability $`p`$ of one, for $`0\le p\le1`$. The probability that at least one path from root to leaf has all labels in state one is at most $`s_l(p)`$ where

```math
      s_0(p)=1,\qquad s_{i+1}(p)=1-(1-p s_i(p))^2 .
```

The [model](AstraLive/Model.lean) indexes trees by their depth. The predicate `Good` requires every incoming label to be absent from its own descendant tree, recursively. All labels must belong to the sampled list. The assignment starts at zero off the list. A repeated entry in that list uses its first draw. This is the finite Bernoulli bound in [the dimension paper](README.md).

The [proof](AstraLive/Solution.lean) includes the positive association argument in its equivalent form for unions, and independence from a bit ignored by an event. The [entry module](AstraLive.lean) prints the axioms of `TreeSurvival.survival_le`. Both review and drafting included separate AI sessions. This is a proposed proof without peer review.

With [elan](https://github.com/leanprover/elan) installed run these commands here.

~~~sh
lake exe cache get
sh check-lean.sh
~~~

The [check script](check-lean.sh) uses Lean 4.36.0 and Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Expect `Lean default kernel accepts the solution` and only `propext`, `Classical.choice` and `Quot.sound` in the axiom list. Module and deprecated import warnings may appear with this pin.

The argument from an embedding, fixed-size comparison, limiting estimates, reweighting, matching and dimension theorems are written. The [finite checks](FINITE.md) use a separate C++17 program with assertions enabled.
