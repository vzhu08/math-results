#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- AdjProducts.score_bounds AdjProducts.power_unique > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
