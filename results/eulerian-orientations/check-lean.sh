#!/bin/sh
set -eu
lake build CircuitDescent CircuitChecks
lake env leanexport CircuitDescent -- CircuitDescent.uniform_bound > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
lake env leanexport CircuitChecks -- CircuitDisk.contract CircuitBessel.ratio_antitone > .lake/extra.export
lake env leanchecker --from-export .lake/extra.export
