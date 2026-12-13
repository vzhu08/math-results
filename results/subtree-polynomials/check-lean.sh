#!/bin/sh
set -eu
lake build Crossings
lake env leanexport Crossings -- Crossings.realize Crossings.realize_reliability Crossings.prescribe Crossings.exactly Crossings.subtree_realization Crossings.tree_reliability Crossings.tree_prescribe Crossings.tree_exactly Crossings.reconstruction_counterexample > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
