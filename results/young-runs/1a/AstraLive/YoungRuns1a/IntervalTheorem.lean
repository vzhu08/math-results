import AstraLive.YoungRuns1a.TargetProof
import AstraLive.YoungRuns1a.SourceScope

namespace YoungRuns1a

/-- The fully quantified failure for the literal maximal-interval count. -/
theorem maximal_interval_nonrecurrence (d N : ℕ) (p : Fin (d+1) → Polynomial ℂ)
    (hp : ∃ i, p i ≠ 0) :
    ∃ n ≥ N, ∑ i, (p i).eval (n : ℂ) * (intervalCount (n + i.val) : ℂ) ≠ 0 :=
  fails_on_tail kauers_zeilberger_conjecture_1a d N p hp

#check maximal_interval_nonrecurrence
#print axioms maximal_interval_nonrecurrence

end YoungRuns1a
