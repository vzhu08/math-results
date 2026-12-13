#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- MixedPlane.mixed_plane_unique > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
