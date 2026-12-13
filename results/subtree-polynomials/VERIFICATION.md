# Verifying subtree polynomials and tree reliability

[Project overview](README.md) · [Crossings and reconstruction](#crossings-and-reconstruction) · [Inflection points](#inflection-points)

Run the commands from this directory with [elan](https://github.com/leanprover/elan) installed. The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. On a fresh checkout, run `lake exe cache get` to fetch the pinned dependency cache.

## Crossings and reconstruction

The nine Lean statements cover the polynomial realizations, prescribed intersections and the 30-vertex counterexample. Further asymptotic claims have written arguments.

Run the [replay script](check-lean.sh) and the [finite checker](verify.py).

```sh
sh check-lean.sh
python3 -B verify.py
```

The script builds [`Crossings.lean`](Crossings.lean) and sends the following declarations with their dependencies to the default kernel.

- `Crossings.realize`
- `Crossings.realize_reliability`
- `Crossings.prescribe`
- `Crossings.exactly`
- `Crossings.subtree_realization`
- `Crossings.tree_reliability`
- `Crossings.tree_prescribe`
- `Crossings.tree_exactly`
- `Crossings.reconstruction_counterexample`

## Inflection points

The [inflection replay script](check-inflections.sh) checks the standalone [arithmetic certificate](InflectionCertificate.lean), then builds [`Crossings.Inflections`](Crossings/Inflections.lean) and checks the exported proofs of these declarations.

- `NodeReliability.tree_one`
- `NodeReliability.tree_three`
- `NodeReliability.counterexample`
- `NodeReliability.brown_mol_false`

```sh
sh check-inflections.sh
python3 -B check-inflections.py
```

The [exact arithmetic checker](check-inflections.py) uses Python 3.7 or later. See the [expected output and scope](INFLECTIONS.md#reproducing-the-tables). The certificate reports no axiom dependencies.

Both replay scripts end with `Lean default kernel accepts the solution`. The exported theorems use `propext`, `Classical.choice` and `Quot.sound`.
