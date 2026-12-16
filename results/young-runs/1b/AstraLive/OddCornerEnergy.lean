import AstraLive.OddBoundary
import AstraLive.OddRunCornerProof

/- Critical injectivity and two tests, adapted from 1a.
The error estimates here are for complex bilinear tests of H. -/
namespace YoungRuns
open scoped InnerProductSpace
noncomputable section

theorem projectQ_zero_of_energy {u : Lattice} (h : energy u = 0) : projectQ u = 0 := by
  have hd := difference_energy 0 u
  rw [h, Real.sqrt_zero, norm_le_zero_iff, sub_eq_zero] at hd
  have hdirection (x : LatticePoint) :
      (projectQ u).val x = (projectQ u).val (x + direction 0) := by
    exact congrArg (fun f : Lattice => f.val x) hd
  have hz (n : ℕ) (j : ℤ) : (projectQ u).val ((n : ℤ) - 1, j) = 0 := by
    induction n with
    | zero => rw [projectQ_apply, ite_eq_right (by simp [Quadrant])]
    | succ n ih =>
      rw [hdirection] at ih
      rw [show (((n : ℤ) - 1, j) + direction 0) = (((n+1 : ℕ) : ℤ) - 1, j) by
        ext <;> simp [direction]] at ih
      exact ih
  apply lp.ext
  funext x
  change (projectQ u).val x = 0
  by_cases hx : Quadrant x
  · have hx' : 0 ≤ x.1 := hx.1
    have he : (((x.1.toNat + 1 : ℕ) : ℤ) - 1, x.2) = x := by ext <;> simp; omega
    exact he ▸ hz (x.1.toNat + 1) x.2
  · rw [projectQ_apply, ite_eq_right hx]

theorem critical_injective : Function.Injective (kernelH criticalH) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have h := critical_energy u
  rw [hu, inner_zero_left, Complex.zero_re, mul_zero] at h
  have hp := projectQ_zero_of_energy (le_antisymm h (energy_nonneg _))
  have hnorm : ‖(criticalH : ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg criticalH_positive.le]
    exact oddCritical_half
  have hr (i : Fin 3) : oddRunWeight (weightedStep criticalH i) u = 0 := by
    rw [← compress_oddRunWeight i hnorm, mul_apply_eq_comp, hp, map_zero]
  simpa only [kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply, hr,
    Finset.sum_const_zero, sub_zero] using hu

theorem H_critical_tail_bounds (b h : Lattice)
    (hh : kernelH criticalH h = tailDifference b) :
    ‖h.val 0‖^2 ≤ 72 * ‖b‖^2 ∧ ‖flipTest (tailDifference b) h‖ ≤ 12 * ‖b‖^2 := by
  have h₁ := critical_energy h
  rw [hh] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (tail_pairing b h)) (by norm_num))
  have he : Real.sqrt (energy h) ≤ 12 * ‖b‖ := by
    by_cases hz : energy h = 0
    · rw [hz, Real.sqrt_zero]
      positivity
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (energy_nonneg _) (Ne.symm hz)))
    rw [← sq, Real.sq_sqrt (energy_nonneg _), mul_assoc]
    exact h₂
  constructor
  · have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [Real.sq_sqrt (energy_nonneg _)] at hs
    linarith only [origin_energy h, hs]
  · rw [flipTest_symm, flipTest, innerSL_apply_apply, norm_inner_symm]
    have hpair := tail_pairing b (barSwap h)
    rw [barSwap_energy] at hpair
    refine hpair.trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq ?_)
    ring

theorem H_corner_energy_tests (b h : Lattice) (hb : ‖b‖^2 ≤ cornerTailSqH)
    (hh : kernelH criticalH h = tailDifference b) :
    (cornerOriginH : ℂ) - h.val 0 ≠ 0 ∧
      (cornerPairingH : ℂ) - flipTest (tailDifference b) h ≠ 0 := by
  obtain ⟨ho,hp⟩ := H_critical_tail_bounds b h hh
  have hne : 0 < cornerOriginH - (h.val 0).re ∧
      0 < cornerPairingH - (flipTest (tailDifference b) h).re := by
    apply corner_nonvanishing_H
    · rw [sub_right_comm, sub_self, zero_sub, neg_sq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans
        (ho.trans (by gcongr))
    · rw [sub_right_comm, sub_self, zero_sub, abs_neg]
      exact (Complex.abs_re_le_norm _).trans (hp.trans (by gcongr))
  constructor
  · intro he
    apply hne.1.ne'
    simpa using congrArg Complex.re he
  · intro he
    apply hne.2.ne'
    simpa using congrArg Complex.re he

end
end YoungRuns
