#!/bin/sh
set -eu
lake build Projection
lake env leanexport Projection -- RareProjection.energy > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
