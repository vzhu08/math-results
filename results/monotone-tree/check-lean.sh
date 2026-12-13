#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- TreeSurvival.survival_le > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
