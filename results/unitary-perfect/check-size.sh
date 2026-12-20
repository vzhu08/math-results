#!/bin/sh
# Run in the project directory after obtaining the pinned Mathlib cache.
set -eu
lake build AstraLive.Solution
lake env leanexport AstraLive.Solution -- \
  Unitary.through100 Unitary.sixth_gt Unitary.proper_through100 \
  > .lake/size100.export
lake env leanchecker --from-export .lake/size100.export
