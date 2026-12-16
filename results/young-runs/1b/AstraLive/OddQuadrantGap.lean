import AstraLive.OddBilateral
import AstraLive.OddIsometricGap
import AstraLive.OddResolvent

/- Projection argument adapted from 1a. -/
namespace YoungRuns
open scoped InnerProductSpace
noncomputable section

theorem pow_scaled_apply (t : ℂ) (A : Operator) (n : ℕ) (u : Lattice) :
    ((t • A)^n) u = t^n • (A^n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, smul_apply, ih,
      map_smul, smul_smul, mul_apply_eq_comp]

theorem compress_oddRunWeight (i : Fin 3) {t : ℂ} (ht : ‖t‖ ≤ 1/2) :
    projectQ * oddRunWeight (t • shift (direction i)) * projectQ = oddRunWeight (weightedStep t i) := by
  apply oddRunWeight_compression _ ((norm_weightedStep t i).trans ht)
  · intro n hn
    apply ContinuousLinearMap.ext
    intro u
    rw [weightedStep, mul_apply_eq_comp, mul_apply_eq_comp, pow_scaled_apply, map_smul,
      pow_scaled_apply, ← compress_shift_pow i n hn, mul_apply_eq_comp, mul_apply_eq_comp]
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_shift _)).trans ht

def energy (u : Lattice) := ∑ i, ‖projectQ u - shift (direction i) (projectQ u)‖^2

theorem energy_nonneg (u : Lattice) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem projectQ_norm (u : Lattice) : ‖projectQ u‖ ≤ ‖u‖ :=
  (projectQ.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_translate 0))


theorem weight_gap (u : Lattice) (i : Fin 3) :
    (1/12) * ‖projectQ u - shift (direction i) (projectQ u)‖^2 ≤
      (1/3) * ‖u‖^2 - (⟪oddRunWeight (weightedStep criticalH i) u, u⟫_ℂ).re := by
  have hnorm : ‖(criticalH : ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg criticalH_positive.le]
    exact oddCritical_half
  have h := isometric_gap (shift (direction i)) (shift_norm _) (projectQ u)
  rw [← compress_oddRunWeight i hnorm, mul_apply_eq_comp, mul_apply_eq_comp, projectQ_inner]
  refine h.trans (sub_le_sub ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (projectQ_norm u) _)
    (by norm_num)

/-- Critical H bound on the entire ambient lattice. -/
theorem critical_energy (u : Lattice) :
    energy u ≤ 12 * (⟪kernelH criticalH u, u⟫_ℂ).re := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_gap u i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply,
    inner_sub_left, sum_inner, Complex.sub_re, Complex.re_sum, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold energy
  push_cast at hs
  linarith only [hs]

end
end YoungRuns
