#!/bin/sh
set -eu
lake build Star
lake env leanexport Star -- Star.symmetric Star.loopless Star.unique_common Star.neighbors Star.order Star.no_star Star.local_bound > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
