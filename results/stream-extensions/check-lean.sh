#!/bin/sh
set -eu
lake build ClockBounds
lake env leanexport ClockBounds -- StreamLag.bounded_lag ResidueWalk.confined > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
