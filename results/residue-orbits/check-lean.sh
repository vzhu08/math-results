#!/bin/sh
set -eu
lake build ResidueChecks
lake env leanexport ResidueChecks -- ResidueOrbits.shifted_terms ResidueOrbits.residue_sets ResidueOrbits.exact_residues > .lake/proof.export
lake env leanchecker --from-export .lake/proof.export
