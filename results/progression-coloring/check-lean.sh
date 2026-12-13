#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- ScoreLists.detect > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
