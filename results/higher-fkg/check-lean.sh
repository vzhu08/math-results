#!/bin/sh
set -eu
lake build Higher
lake env leanexport Higher -- HigherFKG.shared_switch KahnBound.curvature CubeCertificate.covariance > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
