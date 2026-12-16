import AstraLive.YoungRuns1a.IntervalTheorem
import AstraLive.YoungRuns1a.LogDegrees

namespace YoungRuns1a

example :
    ¬ ∃ (d N : ℕ) (p : Fin (d+1) → Polynomial ℂ),
      (∃ i, p i ≠ 0) ∧
      ∀ n ≥ N, ∑ i, (p i).eval (n : ℂ) * (G (n + i.val) : ℂ) = 0 :=
  kauers_zeilberger_conjecture_1a

example (d N : ℕ) (p : Fin (d+1) → Polynomial ℂ) (hp : ∃ i, p i ≠ 0) :
    ∃ n ≥ N, ∑ i, (p i).eval (n : ℂ) *
      (Nat.card {T : Tableau (n + i.val) // T.runsLong} : ℂ) ≠ 0 :=
  maximal_interval_nonrecurrence d N p hp

example :
    ∃ Q : ℕ → Polynomial ℂ,
      YoungRuns.HasLogExpansion
        (fun s : ℝ => ∑' n : ℕ, (G n : ℂ) * ((1/2 - s : ℝ) : ℂ)^(3*n)) Q ∧
      (∀ n j, n < 3*j → (Q n).coeff j = 0) ∧
      (∀ m : ℕ, 0 < m → (Q (3*m)).coeff m ≠ 0) :=
  tableau_log_degrees

end YoungRuns1a
