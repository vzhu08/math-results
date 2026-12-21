import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace Vacancy

/-- Charge each deletion against the original value. This also applies
when that value is zero, without dividing by any complex number. -/
private theorem deletion_cost {α : Type*} [DecidableEq α] {B : ℕ} (hB : 1 ≤ B)
    (f : Finset α → ℂ) (S e : Finset α) (he : e.card ≤ B)
    (h : ∀ T ⊆ S, ∀ i ∈ T, ‖f T - f (T.erase i)‖ ≤
      1 / (100 * (B : ℝ)) * ‖f (T.erase i)‖) :
    100 * (B : ℝ) * ‖f (S \ e) - f S‖ ≤ 2 * e.card * ‖f S‖ := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0 : ℝ) < B := zero_lt_one.trans_le hb
  have hden : 0 < 100 * (B : ℝ) := by linarith
  induction e using Finset.induction_on with
  | empty => simp
  | @insert i e hi ih =>
    rw [card_insert_of_notMem hi] at he ⊢
    have he' : e.card ≤ B := Nat.le_trans (Nat.le_succ _) he
    have hcost := ih he'
    let T := S \ e
    have hdel : S \ insert i e = T.erase i := by
      ext j
      simp only [T, mem_sdiff, mem_insert, mem_erase]
      tauto
    have hsmall : ‖f T - f S‖ ≤ ‖f S‖ / 50 := by
      have hle : (e.card : ℝ) * ‖f S‖ ≤ B * ‖f S‖ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he') (norm_nonneg _)
      apply le_of_mul_le_mul_left _ hb0
      change 100 * (B : ℝ) * ‖f T - f S‖ ≤ _ at hcost
      linarith only [hcost, hle]
    have step : 100 * (B : ℝ) * ‖f (T.erase i) - f T‖ ≤ 2 * ‖f S‖ := by
      by_cases hit : i ∈ T
      · have hz := h T sdiff_subset i hit
        rw [norm_sub_rev, one_div, ← div_eq_inv_mul] at hz
        have hz' := (le_div_iff₀ hden).mp hz
        have htri := dist_triangle (f (T.erase i)) (f T) (f S)
        simp only [dist_eq_norm] at htri
        have hbase := norm_le_norm_sub_add (f (T.erase i)) (f S)
        have hlow := mul_le_mul_of_nonneg_right hb (norm_nonneg (f (T.erase i) - f T))
        linarith only [hz', htri, hbase, hsmall, hlow, norm_nonneg (f S)]
      · simp [erase_eq_of_notMem hit]
    rw [hdel, Nat.cast_add, Nat.cast_one]
    have htri := mul_le_mul_of_nonneg_left (dist_triangle (f (T.erase i)) (f T) (f S)) hden.le
    simp only [dist_eq_norm] at htri
    change 100 * (B : ℝ) * ‖f T - f S‖ ≤ _ at hcost
    linarith only [htri, step, hcost]

theorem deletion {α : Type*} [DecidableEq α] {B : ℕ} (hB : 1 ≤ B)
    (f : Finset α → ℂ) (S e : Finset α) (he : e.card ≤ B)
    (h : ∀ T ⊆ S, ∀ i ∈ T, ‖f T - f (T.erase i)‖ ≤
      1 / (100 * (B : ℝ)) * ‖f (T.erase i)‖) :
    ‖f (S \ e) - f S‖ ≤ (1 / 16 : ℝ) * ‖f S‖ := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0 : ℝ) < B := zero_lt_one.trans_le hb
  have hcost := deletion_cost hB f S e he h
  have hle : (e.card : ℝ) * ‖f S‖ ≤ B * ‖f S‖ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ hb0
  linarith only [hcost, hle, mul_nonneg hb0.le (norm_nonneg (f S))]

end Vacancy
