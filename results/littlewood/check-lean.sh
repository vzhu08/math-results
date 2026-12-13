#!/bin/sh
set -eu
lake build Littlewood
lake env leanexport Littlewood -- Littlewood.infinite_dimension Littlewood.infinite_measure Littlewood.positive > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
