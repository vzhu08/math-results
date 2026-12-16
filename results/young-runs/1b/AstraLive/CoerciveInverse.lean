import Mathlib.Analysis.InnerProductSpace.LaxMilgram

namespace YoungRuns

open scoped InnerProductSpace

/-- A bounded operator on a complex Hilbert space with real-part lower bound
`c ‖x‖²` has a bounded inverse of norm at most `1/c`. The form is allowed
to be nonsymmetric. This is the invertibility implication used for A and T. -/
theorem coercive_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : E, c * ‖v‖ ^ 2 ≤ (⟪T v, v⟫_ℂ).re) :
    ∃ A : E ≃L[ℂ] E, (∀ v, A v = T v) ∧ ‖A.symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp (T.restrictScalars ℝ)
  have hB (v w : E) : B v w = ⟪T v, w⟫_ℝ := by simp [B]
  have hcB : IsCoercive B := by
    refine ⟨c, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq, hB, real_inner_eq_re_inner ℂ]
    exact h v
  let A₀ := hcB.continuousLinearEquivOfBilin
  have hA₀ (v : E) : A₀ v = T v :=
    (hcB.unique_continuousLinearEquivOfBilin fun w => (hB v w).symm).symm
  have hT : Function.Bijective T := by
    have hEq : (A₀ : E → E) = T := funext hA₀
    rw [← hEq]
    exact A₀.bijective
  let A := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.1) (LinearMap.range_eq_top.mpr hT.2)
  have hA (v : E) : A v = T v := rfl
  refine ⟨A, hA, ContinuousLinearMap.opNorm_le_bound A.symm.toContinuousLinearMap
    (inv_nonneg.mpr hc.le) fun y => ?_⟩
  change ‖A.symm y‖ ≤ c⁻¹ * ‖y‖
  let v := A.symm y
  have htv : T v = y := (hA v).symm.trans (A.apply_symm_apply y)
  by_cases hv : v = 0
  · change ‖v‖ ≤ c⁻¹ * ‖y‖
    rw [hv, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvb : c * ‖v‖ ≤ ‖y‖ := by
      apply (mul_le_mul_iff_left₀ hn).mp
      calc
        c * ‖v‖ * ‖v‖ = c * ‖v‖ ^ 2 := by rw [sq, mul_assoc]
        _ ≤ (⟪T v, v⟫_ℂ).re := h v
        _ = ⟪y, v⟫_ℝ := by
          change (⟪T v, v⟫_ℂ).re = (⟪y, v⟫_ℂ).re
          rw [htv]
        _ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm _ _
    exact (le_inv_mul_iff₀ hc).mpr hvb

end YoungRuns
