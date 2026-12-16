import AstraLive.KauersZeilberger1b
import AstraLive.OddRunEulerProof
import AstraLive.OddRunTableauxProof

namespace YoungRuns

/-- If H were eventually P-recursive, its odd-run ballot-word series in
the total length would satisfy a nonzero homogeneous formal Euler equation. -/
theorem conjecture1b_of_no_euler_equation (h : NoBallotEuler) : Conjecture1b := by
  intro hrec
  have heuler := recurrence_to_stretched_euler _ (d := 3) (by decide) hrec
  simp only [H_eq_card_odd_ballot_word] at heuler
  exact h heuler

end YoungRuns
