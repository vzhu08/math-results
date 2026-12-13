#!/bin/sh
set -eu
lake build Unitary
lake env leanexport Unitary -- Unitary.no_return Unitary.Tail.bound Unitary.reserve Unitary.Size.interval Unitary.Size.slack > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
