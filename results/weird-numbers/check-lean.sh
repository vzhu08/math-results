#!/bin/sh
set -eu
lake build Iannucci
lake env leanexport Iannucci -- Iannucci.reduction Iannucci.quotient_sq Iannucci.strong Iannucci.conjecture_six > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
