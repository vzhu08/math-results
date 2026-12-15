import AstraLive.KauersZeilberger1b
import AstraLive.OddRunTableauxProof
import AstraLive.AnalyticEulerProof
import Mathlib.Analysis.SpecificLimits.Normed

namespace YoungRuns

private theorem H_le_all_words (n : ℕ) : H n ≤ 3 ^ (3 * n) := by
  rw [H_eq_card_odd_ballot_word]
  have h := Fintype.card_le_of_injective
    (fun w : OddBallotWord n => (w.val : Label n → Row)) Subtype.val_injective
  simpa [Fintype.card_fun] using h

/-- The actual tableau series is analytic on a disk of radius at least `1/3`.
Every coefficient is bounded by the total number of row words of its length. -/
theorem H_weighted_summable {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1 / 3) :
    WeightedSummable (stretch 3 fun n => (H n : ℂ)) r := by
  have h3r : ‖(3 * r : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hr)]
    linarith
  intro k
  apply (summable_pow_mul_geometric_of_norm_lt_one k h3r).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hcoeff : ‖PowerSeries.coeff n (stretch 3 fun m => (H m : ℂ))‖ ≤ (3 : ℝ) ^ n := by
      rw [stretch, PowerSeries.coeff_mk]
      by_cases hdvd : 3 ∣ n
      · obtain ⟨m, rfl⟩ := hdvd
        rw [ite_eq_left (dvd_mul_right 3 _), Nat.mul_div_cancel_left _ (by decide),
          Complex.norm_natCast]
        exact_mod_cast H_le_all_words m
      · rw [ite_eq_right hdvd, norm_zero]
        positivity
    rw [mul_pow]
    calc
      _ ≤ (n : ℝ) ^ k * (3 : ℝ) ^ n * r ^ n := by gcongr
      _ = _ := mul_assoc _ _ _

/-- An eventual recurrence for the actual odd-run tableau count would give a
nonzero analytic Euler equation on the entire disk `‖z‖ < 1/3`. -/
theorem H_recurrence_to_analytic_euler (h : EventuallyPRecursive fun n => (H n : ℂ)) :
    ∃ (r : ℕ) (q : ℕ → Polynomial ℂ), (∃ i ≤ r, q i ≠ 0) ∧
      ∀ z : ℂ, ‖z‖ < 1 / 3 →
        ∑ i ∈ Finset.range (r + 1), z ^ (3 * (r - i)) *
          ∑ k ∈ (q i).support, (q i).coeff k *
            (analyticEuler^[k]) (realizeSeries (stretch 3 fun n => (H n : ℂ))) z = 0 := by
  obtain ⟨r, q, hq, heq⟩ := recurrence_to_stretched_euler _ (d := 3) (by decide) h
  refine ⟨r, q, hq, fun z hz => ?_⟩
  obtain ⟨s, hzs, hs⟩ := exists_between hz
  have hspos := (norm_nonneg z).trans_lt hzs
  exact realize_euler_equation (H_weighted_summable hspos.le hs) hspos hzs _ _ _ heq

end YoungRuns
