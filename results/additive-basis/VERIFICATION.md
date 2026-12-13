# What the checks establish

Vincent Zhu (research direction) and OpenAI Codex (construction, proof, code and verification) · v1 · 13 December 2026

The [pointwise representation bound](README.md) and [its strengthening](GROUPS.md) are written proofs for review. The Lean theorem covers one finite algebraic step in [Masks §1](MASKS.md). Separate AI sessions reviewed the argument and drafted the Lean code. These checks do not establish priority or peer review.

## The exact Lean theorem

See [the hypotheses and label](AstraLive/Model.lean) and [the exported theorem `MixedPlane.mixed_plane_unique`](AstraLive/Solution.lean). Let $`p>30`$ be an odd prime. Fix distinct integers $`a,b`$ between 1 and 30 and a coloring $`C`$ satisfying `SymmetricObstruction p a b C`. For inputs $`x,y`$ modulo $`p`$, knowing $`x+y`$, $`ax^2+by^2`$ and the ordered labels of $`ax,by`$ determines $`x,y`$. Each label records a color, parity and a bin of the least nonnegative representative. Fixed shifts in the vertical sum cancel.

The hypothesis on $`C`$ follows from the [stated progression coloring](MASKS.md) by a written argument. Extend the coloring arbitrarily outside $`[0,p)`$. In any counterexample to the hypothesis let $`g`$ be the gcd of the absolute differences within the pairs. Dividing the differences in absolute value by $`g`$ gives $`a/\gcd(a,b)`$ and $`b/\gcd(a,b)`$. These are distinct and at most 30. The four endpoints have a common center in pairs. If $`g`$ is even they lie on a progression of step $`g/2`$. If $`g`$ is odd use step $`g`$, since twice every difference of endpoints is divisible by $`g`$. The span in steps is at most 60 in both cases. Two repeated pairs are impossible.

The existence and size bound for the coloring are external written inputs. The Lean proof does not cover them, the projection estimates, the probability bounds or the infinite construction.

## Reproduction

In this directory with [elan](https://github.com/leanprover/elan), use the pinned Lean 4.36.0 and [Mathlib revision fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
sh check-lean.sh
~~~

The entry module prints the transitive axioms `propext`, `Classical.choice` and `Quot.sound`. The [script](check-lean.sh) exports the declaration with its dependencies and runs the default kernel on the export. The expected final message is `Lean default kernel accepts the solution`. Import-style warnings are harmless.

For the [finite checks](check.py) run `python3 -B check.py` with Python 3.7 or later and assertions enabled. Expected output follows.

~~~text
Ordered plane pairs 465992
Bin collisions separated 488622
Boundary corrections 390625
Schedule states 992
Later stage pairs and maximum interior cuts 490545 11
~~~

The collision examples record the even-position base-five digits. A nonzero difference of equal colors would have odd 5-adic order. The ratios of slopes from the two types have 5-adic order 1, so both differences cannot have this property. The number of test colors grows too quickly for the infinite theorem. The schedule checks use reduced bit lengths. They test the geometry of the partitions and do not estimate a probability.
