import AstraLive.YoungRuns1a.GPairing
import AstraLive.YoungRuns1a.GPairExact
import AstraLive.YoungRuns1a.GTailReal

namespace YoungRuns1a

/-- Kauers–Zeilberger Conjecture 1a for the count of bijective standard
fillings of the three-row rectangle without singleton runs, allowing
arbitrary finite initial exceptions and complex polynomial coefficients. -/
theorem kauers_zeilberger_conjecture_1a :
    ¬ EventuallyPRecursive (fun n => (G n : ℂ)) := by
  obtain ⟨S⟩ := setup_exists
  have ht := GJet.tail_limit S
  refine conjecture1a_of_corner S cubicRate_ne adjustMass (GJet.tailVector S)
    (GJet.tail_source (GJet.unweighted_limit S) ht) (GJet.tail_sq ht)
    S.origin_value ?_ S.right_ne
  rw [GJet.pair_identity,GJet.pairing_exact,GJet.pairing_interpret]

example : Conjecture1a := kauers_zeilberger_conjecture_1a

#check kauers_zeilberger_conjecture_1a
#print axioms kauers_zeilberger_conjecture_1a

end YoungRuns1a
