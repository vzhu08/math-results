#!/bin/sh
set -eu
lake build Window
lake env leanexport Window -- StoppedChain.potential WindowEnergy.interval > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
