import AstraLive.YoungRuns1a.Bilateral
import AstraLive.YoungRuns1a.IsometricGap
import AstraLive.YoungRuns1a.LocalModelDefinition
import AstraLive.YoungRuns1a.OriginSeries

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

theorem pow_scaled_apply (t : ℂ) (A : Operator) (n : ℕ) (u : Lattice) :
    ((t • A)^n) u = t^n • (A^n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, smul_apply, ih,
      map_smul, smul_smul, mul_apply_eq_comp]

theorem compress_runWeight (i : Fin 3) {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    projectQ * runWeight (t • shift (step i)) * projectQ = runWeight (weightedStep t i) := by
  apply runWeight_compression _ ((norm_weightedStep t i).trans ht)
  · intro n hn
    apply ContinuousLinearMap.ext
    intro u
    rw [weightedStep, mul_apply_eq_comp, mul_apply_eq_comp, pow_scaled_apply, map_smul,
      pow_scaled_apply, ← compress_shift_pow i n hn, mul_apply_eq_comp, mul_apply_eq_comp]
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_shift _)).trans ht

def energy (u : Lattice) := ∑ i, ‖projectQ u - shift (step i) (projectQ u)‖^2

theorem energy_nonneg (u : Lattice) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem projectQ_norm (u : Lattice) : ‖projectQ u‖ ≤ ‖u‖ :=
  (projectQ.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_translate 0))

variable {t : ℝ}

theorem weight_gap (ht : 0 ≤ t) (ht' : t ≤ 1/2) (u : Lattice) (i : Fin 3) :
    gapConstant t * ‖projectQ u - shift (step i) (projectQ u)‖^2 ≤
      scalarWeight t * ‖u‖^2 - (⟪runWeight (weightedStep t i) u, u⟫_ℂ).re := by
  have hnorm : ‖(t : ℂ)‖ ≤ 1/2 := by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact ht'
  have h := isometric_gap (shift (step i)) (shift_norm _) ht ht' (projectQ u)
  rw [← compress_runWeight i hnorm, mul_apply_eq_comp, mul_apply_eq_comp, projectQ_inner]
  refine h.trans (sub_le_sub ?_ le_rfl)
  have hpos : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (projectQ_norm u) _)
    (div_nonneg (sq_nonneg _) hpos.le)

/-- The full operator estimate, also on vectors not supported in the quadrant. -/
theorem quadrant_gap (ht : 0 ≤ t) (ht' : t ≤ 1/2) (u : Lattice) :
    criticalParameter t * ‖u‖^2 + gapConstant t * energy u ≤ (⟪L t u, u⟫_ℂ).re := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_gap ht ht' u i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [L, walkKernel, sub_apply, one_apply_eq_self, sum_apply,
    inner_sub_left, sum_inner, Complex.sub_re, Complex.re_sum, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  change (1 - 3 * scalarWeight t) * ‖u‖^2 + gapConstant t * energy u ≤ _
  unfold energy
  push_cast at hs
  linarith only [hs]

theorem critical_energy (u : Lattice) :
    energy u ≤ 21 * (⟪L (1/2) u, u⟫_ℂ).re := by
  have h := quadrant_gap (t := 1/2) (by norm_num) le_rfl u
  norm_num [criticalParameter, gapConstant] at h
  linarith only [h]

theorem uniform_gap (ht : 1/4 ≤ t) (ht' : t ≤ 1/2) (u : Lattice) :
    criticalParameter t * ‖u‖^2 + (1/256) * energy u ≤ (⟪L t u, u⟫_ℂ).re := by
  have ht₀ : 0 ≤ t := by linarith
  refine le_trans ?_ (quadrant_gap ht₀ ht' u)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg u)
  have h₁ : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
  have h₂ : 0 < 1+t+t^2 := by positivity
  have hl := pow_le_pow_left₀ (by norm_num) ht 3
  have hu := mul_le_mul (show 1-t+t^2 ≤ 1 by nlinarith)
    (show 1+t+t^2 ≤ 2 by nlinarith) h₂.le zero_le_one
  unfold gapConstant
  rw [le_div_iff₀ (by positivity)]
  linarith only [hl, hu]

theorem subcritical_inverse_bound (ht : 0 ≤ t) (ht' : t < 1/2) (u : Lattice) :
    criticalParameter t * ‖resolvent t u‖ ≤ ‖u‖ := by
  have hnorm : ‖(t : ℂ)‖ < 1/2 := by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact ht'
  let v := resolvent t u
  have hv : L t v = u := by
    change (L t * Ring.inverse (L t)) u = u
    rw [Ring.mul_inverse_cancel _ (L_unit hnorm)]
    rfl
  by_cases hz : v = 0
  · change criticalParameter t * ‖v‖ ≤ _
    simp [hz]
  have hp := norm_pos_iff.mpr hz
  apply (mul_le_mul_iff_left₀ hp).mp
  have hgap : 0 ≤ gapConstant t := by
    have : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
    unfold gapConstant
    positivity
  have h := (le_add_of_nonneg_right (mul_nonneg hgap (energy_nonneg v))).trans
    (quadrant_gap ht ht'.le v)
  rw [hv, sq, ← mul_assoc] at h
  exact h.trans (re_inner_le_norm (𝕜 := ℂ) u v)

end
end YoungRuns1a
