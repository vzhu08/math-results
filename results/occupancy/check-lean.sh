#!/bin/sh
set -eu
lake build Tilt
lake env leanexport Tilt -- OccupancyTilt.row_ratio > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
