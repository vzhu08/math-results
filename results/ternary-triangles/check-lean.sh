#!/bin/sh
set -eu
lake build TernaryChecks
lake env leanexport TernaryChecks -- TernaryPaths.clipped_bound TernaryStars.mean_bound > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
