import AstraLive.Defs

open ContinuousLinearMap
namespace SmallRows

variable {K R X : Type*} [RCLike K]
  [NormedAddCommGroup R] [NormedSpace K R]
  [NormedAddCommGroup X] [NormedSpace K X]

lemma scale_bound (U : R →ₗ[K] X) (w : X →L[K] K) (b : ℝ)
    (h : ∀ a, ‖U a‖ ≤ 1 → ‖a‖ ≤ 1 → ‖w (U a)‖ ≤ b) :
    ∀ a, ‖w (U a)‖ ≤ b * max ‖U a‖ ‖a‖ := by
  intro a
  by_cases ha : a = 0
  · simp [ha]
  let s := max ‖U a‖ ‖a‖
  have hs : 0 < s := lt_of_lt_of_le (norm_pos_iff.mpr ha) (le_max_right _ _)
  let c : K := (↑s : K)⁻¹
  have hc : ‖c‖ = s⁻¹ := by
    simp only [c, norm_inv, RCLike.norm_ofReal, abs_of_pos hs]
  have hx : ‖U (c • a)‖ ≤ 1 := by
    rw [map_smul, norm_smul, hc, inv_mul_le_iff₀ hs, mul_one]
    exact le_max_left _ _
  have hy : ‖c • a‖ ≤ 1 := by
    rw [norm_smul, hc, inv_mul_le_iff₀ hs, mul_one]
    exact le_max_right _ _
  have hz := h (c • a) hx hy
  rw [map_smul, map_smul, norm_smul, hc, inv_mul_le_iff₀ hs, mul_comm s] at hz
  exact hz

lemma upper {T : R →ₗ[K] X} {w : X →L[K] K} {b : ℝ} (hw : Witness T w b)
    (u : X →L[K] K) (hu : Domain T u) : b ≤ ‖w - u‖ := by
  obtain ⟨C,hC,hu⟩ := hu
  by_contra! h
  let t := (b - ‖w - u‖) / (C+1)
  have hp : 0 < C+1 := by linarith
  have ht : 0 < t := div_pos (sub_pos.mpr h) hp
  obtain ⟨a, hT, ha, hb⟩ := hw t ht
  have he : t*(C+1) = b - ‖w-u‖ := div_mul_cancel₀ _ hp.ne'
  have hz := (w-u).le_opNorm (T a)
  have h₁ := hz.trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  have h₂ := (hu a).trans (mul_le_mul_of_nonneg_left ha hC)
  have h₃ : ‖w (T a)‖ ≤ ‖(w-u) (T a)‖ + ‖u (T a)‖ := by
    change ‖w (T a)‖ ≤ ‖w (T a) - u (T a)‖ + ‖u (T a)‖
    simpa only [sub_add_cancel] using norm_add_le (w (T a) - u (T a)) (u (T a))
  linarith

end SmallRows
