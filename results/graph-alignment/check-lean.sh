#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- AnchorTree.overlap_bound Agreement.trimmed_score > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
