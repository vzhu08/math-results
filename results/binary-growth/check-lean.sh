#!/bin/sh
set -eu
lake build NormBound
lake env leanexport NormBound -- BinaryGrowth.norm_bound > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
