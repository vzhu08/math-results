#!/bin/sh
set -eu
lake env lean InflectionCertificate.lean
lake build +Crossings.Inflections
lake env leanexport Crossings.Inflections -- \
  NodeReliability.tree_one NodeReliability.tree_three \
  NodeReliability.counterexample NodeReliability.brown_mol_false \
  > .lake/inflections.export
lake env leanchecker --from-export .lake/inflections.export
