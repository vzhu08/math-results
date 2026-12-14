#!/bin/sh
set -eu
lake build FifthBox
lake env leanexport FifthBox -- LucasValues.fifth_box > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
