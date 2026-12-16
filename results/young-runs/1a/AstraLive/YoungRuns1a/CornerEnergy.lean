import AstraLive.YoungRuns1a.Boundary
import AstraLive.YoungRuns1a.Kernel
import AstraLive.YoungRuns1a.CornerValues

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

theorem projectQ_zero_of_energy {u : Lattice} (h : energy u = 0) : projectQ u = 0 := by
  have hd := difference_energy 0 u
  rw [h, Real.sqrt_zero, norm_le_zero_iff, sub_eq_zero] at hd
  have hstep (x : Point) :
      (projectQ u).val x = (projectQ u).val (x + step 0) := by
    exact congrArg (fun f : Lattice => f.val x) hd
  have hz (n : ℕ) (j : ℤ) : (projectQ u).val ((n : ℤ) - 1, j) = 0 := by
    induction n with
    | zero => rw [projectQ_apply, ite_eq_right (by simp [Quadrant])]
    | succ n ih =>
      rw [hstep] at ih
      rw [show (((n : ℤ) - 1, j) + step 0) = (((n+1 : ℕ) : ℤ) - 1, j) by
        ext <;> simp [step]] at ih
      exact ih
  apply lp.ext
  funext x
  change (projectQ u).val x = 0
  by_cases hx : Quadrant x
  · have hx' : 0 ≤ x.1 := hx.1
    have he : (((x.1.toNat + 1 : ℕ) : ℤ) - 1, x.2) = x := by ext <;> simp; omega
    exact he ▸ hz (x.1.toNat + 1) x.2
  · rw [projectQ_apply, ite_eq_right hx]

theorem critical_injective : Function.Injective (L (1/2)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have h := critical_energy u
  rw [hu, inner_zero_left, Complex.zero_re, mul_zero] at h
  have hp := projectQ_zero_of_energy (le_antisymm h (energy_nonneg _))
  have hnorm : ‖(1/2 : ℂ)‖ ≤ 1/2 := by norm_num
  have hr (i : Fin 3) : runWeight (weightedStep (1/2) i) u = 0 := by
    rw [← compress_runWeight i hnorm, mul_apply_eq_comp, hp, map_zero]
  simpa only [L, walkKernel, sub_apply, one_apply_eq_self, sum_apply, hr,
    Finset.sum_const_zero, sub_zero] using hu

/-- The two scalar tests after solving the critical equation. The hypotheses
on b concern the tail of the source, not the unknown solution h. -/
theorem corner_energy_tests (b h : Lattice) (hb : ‖b‖^2 = cornerTailSq)
    (hh : L (1/2) h = tailDifference b) :
    (cornerOrigin : ℂ) - h.val 0 ≠ 0 ∧
      (cornerPairing : ℂ) - ⟪J h, tailDifference b⟫_ℂ ≠ 0 := by
  obtain ⟨⟨ho, _⟩, ⟨hg, _⟩, ⟨_, ht⟩⟩ := corner_value_enclosures
  have henergy : (Real.sqrt (energy h))^2 ≤ 21 * ‖b‖ * Real.sqrt (energy h) := by
    rw [Real.sq_sqrt (energy_nonneg _), mul_assoc]
    have h₁ := critical_energy h
    rw [hh] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans (tail_pairing b h)) (by norm_num))
  have hpoint : 2 * (h.val 0).re^2 ≤ (Real.sqrt (energy h))^2 := by
    rw [Real.sq_sqrt (energy_nonneg _)]
    apply le_trans _ (origin_energy h)
    rw [← sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (Complex.abs_re_le_norm _) _) (by norm_num)
  have hpair : |(⟪J h, tailDifference b⟫_ℂ).re| ≤ ‖b‖ * Real.sqrt (energy h) := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_inner_symm, ← J_energy h]
    exact tail_pairing b (J h)
  have htests := corner_nonzero_of_bounds ho hg
    (by rw [hb]; linarith only [ht] : ‖b‖^2 < 37 / 250) (norm_nonneg _)
    (Real.sqrt_nonneg _) henergy hpoint hpair
  constructor
  · intro he
    apply htests.1
    simpa using congrArg Complex.re he
  · intro he
    apply htests.2
    simpa using congrArg Complex.re he

end
end YoungRuns1a
