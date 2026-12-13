#!/bin/sh
set -eu
lake build Gap
lake env leanexport Gap -- Gap.exponential > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
