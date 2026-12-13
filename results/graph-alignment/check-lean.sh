#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- AnchorTree.overlap_bound Agreement.trimmed_score ForestMerges.loss_bound OrbitLabels.bias_bound OMA.S_mo_221066.main > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
