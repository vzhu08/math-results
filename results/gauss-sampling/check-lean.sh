#!/bin/sh
set -eu
lake build Hager
lake env leanexport Hager -- Hager.interval_bound Hager.gauss_weights Hager.gauss_bound Hager.hager_gauss Hager.radau Hager.sharp > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
