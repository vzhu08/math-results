import Mathlib.Analysis.InnerProductSpace.LaxMilgram

namespace YoungRuns1a

open scoped InnerProductSpace

private theorem real_coercive_inverse {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (L : V →L[ℝ] V) {C : ℝ} (hC : 0 < C)
    (h : ∀ v, C * ‖v‖ ^ 2 ≤ ⟪L v, v⟫_ℝ) :
    ∃ Q : V ≃L[ℝ] V, (∀ v, Q v = L v) ∧ ∀ v, C * ‖Q.symm v‖ ≤ ‖v‖ := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hb : IsCoercive B := ⟨C, hC, fun v => by
    simpa [B, pow_two, mul_assoc] using h v⟩
  let Q := hb.continuousLinearEquivOfBilin
  have hQ (v : V) : Q v = L v :=
    (hb.unique_continuousLinearEquivOfBilin (fun w => by simp [B])).symm
  have hlo (u : V) : C * ‖u‖ ≤ ‖L u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp
      calc
        C * ‖u‖ * ‖u‖ = C * ‖u‖ ^ 2 := by rw [pow_two, mul_assoc]
        _ ≤ ⟪L u, u⟫_ℝ := h u
        _ ≤ ‖L u‖ * ‖u‖ := real_inner_le_norm _ _
  refine ⟨Q, hQ, fun v => ?_⟩
  simpa only [← hQ, Q.apply_symm_apply] using hlo (Q.symm v)

/-- The uniform real-part lower bound for a complex Hilbert-space operator
gives invertibility with the same lower bound for the inverse estimate. -/
theorem coercive_inverse {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (L : V →L[ℂ] V) {C : ℝ} (hC : 0 < C)
    (h : ∀ v, C * ‖v‖ ^ 2 ≤ (⟪L v, v⟫_ℂ).re) :
    ∃ Q : V ≃L[ℂ] V, (∀ v, Q v = L v) ∧ ∀ v, C * ‖Q.symm v‖ ≤ ‖v‖ := by
  let _ := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨Q, hQ, hnorm⟩ := real_coercive_inverse (L.restrictScalars ℝ) hC
    (fun v => by
      change C * ‖v‖ ^ 2 ≤ (⟪L v, v⟫_ℂ).re
      exact h v)
  have hbij : Function.Bijective L := by
    have he : (L : V → V) = Q := funext fun v => (hQ v).symm
    rw [he]
    exact Q.bijective
  let Qc := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hbij.injective)
    (LinearMap.range_eq_top.mpr hbij.surjective)
  refine ⟨Qc, fun _ => rfl, fun v => ?_⟩
  have he : Q.symm v = Qc.symm v := by
    apply Q.injective
    rw [Q.apply_symm_apply, hQ]
    change v = Qc (Qc.symm v)
    exact (Qc.apply_symm_apply v).symm
  rw [← he]
  exact hnorm v

end YoungRuns1a
