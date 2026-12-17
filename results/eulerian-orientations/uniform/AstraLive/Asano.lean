import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar Asano contraction in the open unit disk. -/

namespace CircuitDisk

theorem contract (a b c d : ℂ)
    (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → a + b*u + c*v + d*u*v ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → a + d*z ≠ 0 := by
  have row (x y : ℂ) (hn : ∀ v : ℂ, ‖v‖ < 1 → x + y*v ≠ 0) : ‖y‖ ≤ ‖x‖ := by
    by_contra! hl
    have yp := lt_of_le_of_lt (norm_nonneg x) hl
    have hy : y ≠ 0 := norm_pos_iff.mp yp
    have hs : ‖-x/y‖ < 1 := by
      rw [norm_div, norm_neg, div_lt_one yp]
      exact hl
    apply hn (-x/y) hs
    rw [mul_div_cancel₀ _ hy]
    exact add_neg_cancel x
  have diag (p q : ℂ)
      (hp : ∀ u : ℂ, ‖u‖ < 1 → ‖q + d*u‖ ≤ ‖a + p*u‖)
      (w : ℂ) (hw : ‖w‖ < 1) :
      ‖q‖^2 + ‖d*w‖^2 ≤ ‖a‖^2 + ‖p‖^2 := by
    have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hp w hw)
    have h₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hp (-w) (by simpa only [norm_neg] using hw))
    simp only [mul_neg, ← sub_eq_add_neg, Complex.sq_norm, Complex.normSq_add,
      Complex.normSq_sub] at h₁ h₂
    have hn : ‖p*w‖ ≤ ‖p‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hw.le
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
    simp only [Complex.sq_norm] at hs ⊢
    linarith only [h₁, h₂, hs]
  have bound (w : ℂ) (hw : ‖w‖ < 1) : ‖d*w‖ ≤ ‖a‖ := by
    have h₁ := diag b c (fun u hu => row _ _ (fun v hv => by
      convert h u v hu hv using 1
      ring)) w hw
    have h₂ := diag c b (fun u hu => row _ _ (fun v hv => by
      convert h v u hv hu using 1
      ring)) w hw
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith only [h₁, h₂]
  intro z hz hz0
  have ha : a ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  have hd : d ≠ 0 := by
    intro he
    rw [he, zero_mul, add_zero] at hz0
    exact ha hz0
  obtain ⟨t, hzt, ht⟩ := exists_between hz
  have htn : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg z).trans hzt.le)]
  have hbd := bound (t : ℂ) (htn.trans_lt ht)
  rw [norm_mul, htn] at hbd
  have heq : ‖a‖ = ‖d‖*‖z‖ := by
    rw [eq_neg_of_add_eq_zero_left hz0, norm_neg, norm_mul]
  exact (mul_lt_mul_of_pos_left hzt (norm_pos_iff.mpr hd)).not_ge (hbd.trans_eq heq)

end CircuitDisk
