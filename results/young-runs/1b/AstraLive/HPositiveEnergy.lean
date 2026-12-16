import AstraLive.HSubcriticalGap
import AstraLive.OddCornerEnergy

noncomputable section
namespace YoungRuns.HGap
open Filter Set Topology
open scoped InnerProductSpace

variable {t : ℝ}

theorem step (ht : Good t) (u : Lattice) (i : Fin 3) :
    (1/14) * ‖projectQ u - shift (direction i) (projectQ u)‖^2 ≤
      (1/3) * ‖u‖^2 - (⟪oddRunWeight (weightedStep t i) u, u⟫_ℂ).re := by
  have hnorm : ‖(t : ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2.1
  have h := estimate ht (shift (direction i)) (shift_norm _) (projectQ u)
  rw [← compress_oddRunWeight i hnorm, mul_apply_eq_comp, mul_apply_eq_comp, projectQ_inner]
  refine h.trans (sub_le_sub ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (projectQ_norm u) _)
    (by norm_num)

theorem form (ht : Good t) (u : Lattice) :
    energy u ≤ 14 * (⟪kernelH t u, u⟫_ℂ).re := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step ht u i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  rw [kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply,
    inner_sub_left, sum_inner, Complex.sub_re, Complex.re_sum, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  unfold energy
  push_cast at hs
  linarith only [hs]


theorem tail (ht : Good t) (b h : Lattice)
    (hh : kernelH t h = tailDifference b) :
    ‖h.val 0‖^2 ≤ 98 * ‖b‖^2 ∧ ‖flipTest (tailDifference b) h‖ ≤ 14 * ‖b‖^2 := by
  have h₁ := form ht h
  rw [hh] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (tail_pairing b h)) (by norm_num))
  have he : Real.sqrt (energy h) ≤ 14 * ‖b‖ := by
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


theorem margins {v : Lattice} (b : Lattice) (h : v = tailDifference b) (hb : ‖b‖^2 ≤ cornerTailSqH) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      ‖flipTest mass (localInverseH s v)‖ ≤ 1 ∧
      ‖flipTest v (localInverseH s v)‖ ≤ 14/100 := by
  filter_upwards [near,Ioo_mem_nhdsGT criticalH_positive] with s hs ht
  have hh : kernelH ((criticalH-s:ℝ):ℂ) (localInverseH s v) = tailDifference b := by
    change (localKernelH s * Ring.inverse (localKernelH s)) v = _
    rw [Ring.mul_inverse_cancel _ (H_local_unit ht),one_apply_eq_self,h]
  obtain ⟨ho,hp⟩ := tail hs b _ hh
  rw [flipTest_mass]
  have hk := corner_bounds_H.2.2.2
  constructor
  · nlinarith only [hb,hk,ho]
  · rw [← h] at hp
    linarith only [hb,hk,hp]

end YoungRuns.HGap
