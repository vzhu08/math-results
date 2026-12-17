import AstraLive.Defs

/-! Uniform approximation by varying compact sets and the conclusion of Riesz's lemma. -/
noncomputable section
namespace Escape
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice_closed (T : E ≃L[ℝ] E) (M : ℝ) : IsClosed (slice T M) := by
  have h : slice T M = ⋂ j : ℤ, {b | ‖(T ^ j) b‖ ≤ M} := by
    ext; simp only [slice, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le (T ^ j).continuous.norm continuous_const

omit [NormedSpace ℝ E] in
lemma near_compacts {S : Set E}
    (h : ∀ d : ℝ, 0 < d → ∃ C : Set E, IsCompact C ∧
       ∀ x ∈ S, ∃ y ∈ C, dist x y < d) : TotallyBounded S := by
  refine Metric.totallyBounded_iff.mpr (fun ε hε => ?_)
  obtain ⟨C,hC,hn⟩ := h (ε/2) (half_pos hε)
  obtain ⟨F,_,hf,hf'⟩ := hC.finite_cover_balls (half_pos hε)
  refine ⟨F,hf,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := hn x hx
  have hm := hf' hy
  simp only [mem_iUnion, mem_ball] at hm ⊢
  obtain ⟨z,hz,hyz⟩ := hm
  exact ⟨z,hz,by linarith [dist_triangle x y z]⟩

lemma compact_difference {C K : Set E} {r : ℝ}
    (hC : IsCompact C) (hK : IsCompact K) (hr : 0 < r)
    (h : ∀ v : E, ‖v‖ < r → ∃ k ∈ K, k + v ∈ C) :
    FiniteDimensional ℝ E := by
  have hi := (hC.prod hK).image (show Continuous (fun p : E × E => p.1-p.2)
    from continuous_fst.sub continuous_snd)
  apply FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hr) (c := (0 : E))
  apply hi.of_isClosed_subset isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  obtain ⟨k,hk,hk'⟩ := h x (by linarith)
  exact ⟨(k+x,k),⟨hk',hk⟩,by simp⟩

end Escape
