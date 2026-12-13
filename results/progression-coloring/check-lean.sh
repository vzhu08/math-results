#!/bin/sh
set -eu
lake build AstraLive
lake env leanexport AstraLive -- ScoreLists.detect DigitMoments.rank_le_half > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
