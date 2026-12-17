import AstraLive.Defs

noncomputable section
namespace Escape
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slow_ramp (T : E ≃L[ℝ] E) (b : E) (a : ℝ) (j : ℤ) :
    (a * ((j+1:ℤ):ℝ)) • (T ^ (j+1)) b - T ((a * (j:ℝ)) • (T ^ j) b) = a • (T ^ (j+1)) b := by
  have step : T ((T ^ j) b) = (T ^ (j + 1)) b := by
    change (T * T ^ j) b = (T ^ (j + 1)) b
    rw [add_comm j 1, zpow_add, zpow_one]
  have coeff : a * ((j + 1 : ℤ) : ℝ) - a * (j : ℝ) = a := by
    rw [Int.cast_add, Int.cast_one]
    ring
  rw [map_smul, step, ← sub_smul, coeff]

/-- A uniform two-endpoint consequence of shadowing on a whole orbit slice. -/
lemma endpoints (T : E ≃L[ℝ] E) (hs : shadowing T) {M : ℝ} (hM : 0 < M) :
    ∃ a : ℝ, 0 < a ∧ ∀ (b : E), b ∈ slice T M → ∀ N : ℤ,
      ∃ z e : E, ‖z‖ ≤ 1 ∧ ‖e‖ ≤ 1 ∧
        (T ^ (-N)) e = z - (a * (N : ℝ)) • b := by
  obtain ⟨δ,hδ,H⟩ := hs 1 one_pos
  let a := δ/M
  have ha : 0 < a := div_pos hδ hM
  refine ⟨a,ha,fun b hb N => ?_⟩
  let x := fun j : ℤ => (a * (j : ℝ)) • (T ^ j) b
  have hx (j : ℤ) : ‖x (j+1) - T (x j)‖ ≤ δ := by
    dsimp only [x]
    rw [slow_ramp,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (hb (j+1)) ha.le).trans_eq (div_mul_cancel₀ δ hM.ne')
  obtain ⟨z,hz⟩ := H x hx
  have hi (u : E) : (T ^ (-N)) ((T ^ N) u) = u := by
    change (T ^ (-N) * T ^ N) u = _
    rw [← zpow_add, neg_add_cancel, zpow_zero]
    rfl
  refine ⟨z,(T ^ N) z - x N,?_,hz N,?_⟩
  · have h := hz 0
    simp [x] at h
    exact h
  · dsimp only [x]
    rw [map_sub,hi,map_smul,hi]

end Escape
