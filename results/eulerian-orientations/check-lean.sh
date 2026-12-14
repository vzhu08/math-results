#!/bin/sh
set -eu
lake build CircuitDescent
lake env leanexport CircuitDescent -- CircuitDescent.uniform_bound > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
