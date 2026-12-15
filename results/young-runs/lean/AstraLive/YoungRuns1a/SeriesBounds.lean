import AstraLive.YoungRuns1a.Walks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed

namespace YoungRuns1a

/-- Forgetting the restrictions embeds the tableaux into words of length `3*n`. -/
theorem G_le_all_words (n : ℕ) : G n ≤ 3 ^ (3 * n) := by
  rw [G_eq_card_excursion]
  have hinj : Function.Injective (Excursion.letters (n := n)) := by
    intro E F h
    cases E; cases F; cases h; rfl
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
    Nat.card_le_card_of_injective Excursion.letters hinj

/-- An elementary positive radius of convergence for the actual excursion
series, before using the sharper run-weight majorant. -/
theorem G_series_summable {t : ℂ} (ht : ‖t‖ < 1 / 3) :
    Summable (fun n : ℕ => (G n : ℂ) * t ^ (3 * n)) := by
  have hbase : 3 * ‖t‖ < 1 := by linarith
  have h₀ : 0 ≤ 3 * ‖t‖ := by positivity
  have h₁ : (3 * ‖t‖) ^ 3 < 1 := pow_lt_one₀ h₀ hbase (by decide)
  refine (summable_geometric_of_lt_one (pow_nonneg h₀ 3) h₁).of_norm_bounded ?_
  intro n
  rw [norm_mul, norm_pow, ← pow_mul, mul_pow, ← Complex.ofReal_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast G_le_all_words n)
    (pow_nonneg (norm_nonneg _) _)

end YoungRuns1a
