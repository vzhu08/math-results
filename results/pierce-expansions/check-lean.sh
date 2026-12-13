#!/bin/sh
set -eu
lake build Pierce
lake env leanexport Pierce -- Pierce.five_starts Pierce.separated_of_moments Pierce.outer Pierce.inner Pierce.unoptimized Pierce.exceptional Pierce.beta_bounds Pierce.optimized Pierce.direction_outer Pierce.direction_margins Pierce.direction_regular > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
