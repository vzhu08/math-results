#!/bin/sh
set -eu
lake build Tafula
lake env leanexport Tafula -- Tafula.obstruction Tafula.regularity Tafula.no_triples Tafula.counterexample > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
