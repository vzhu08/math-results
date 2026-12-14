#!/bin/sh
set -eu
lake build Thinning
lake env leanexport Thinning -- DirectedThinning.directed > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
