#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- Spine.sparsity Spine.density_zero Spine.restricted_abundance Spine.abundance Spine.tree_abundance Spine.tree_exponent > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
