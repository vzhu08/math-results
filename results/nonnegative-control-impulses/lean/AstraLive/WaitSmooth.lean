import AstraLive.Flow
import AstraLive.Density

namespace NonnegativeControl
open MeasureTheory

theorem later {d : ℕ} {β : Option (Fin d) → ℝ}
    (hA : AnalyticOnNhd ℝ (col β) Set.univ)
    (hspan : ∀ p : State d →L[ℝ] ℝ, (∀ s, p (col β s) = 0) → p = 0)
    {x : State d} {T S : ℝ} (hT : 0 ≤ T) (h : T < S)
    {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 T)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : goal β = flow β T x + ∑ i, w i • col β (a i)) :
    ∃ μ, regular S μ ∧ goal β = flow β S x + ∫ s, col β s ∂μ := by
  have hr := sub_pos.mpr h
  have has (i : ι) : S - T + a i ∈ Set.Icc 0 S :=
    ⟨add_nonneg hr.le (ha i).1, by linarith [(ha i).2]⟩
  obtain ⟨g,hg,hm,he⟩ := smooth_atoms (col β) hA hspan hr (sub_le_self S hT)
    (fun i => S - T + a i) has w hw
  refine ⟨_, ⟨g,hg,hm,rfl⟩, ?_⟩
  have had := congrArg (advance β (S-T)) hv
  rw [map_add, ← flow_add, sub_add_cancel, map_sum] at had
  simp only [map_smul, ← col_add] at had
  rw [← he, waiting β hr.le]
  change goal β = flow β S x + (goal β - advance β (S-T) (goal β) + _)
  rw [had]
  abel

theorem lower_glb {s : Set ℝ} {T : ℝ} (hl : ∀ t ∈ s, T ≤ t)
    (hu : ∀ t, T < t → t ∈ s) : IsGLB s T := by
  refine ⟨fun t ht => hl t ht, ?_⟩
  intro a ha
  by_contra! h
  obtain ⟨u,hu₁,hu₂⟩ := exists_between h
  exact (not_le_of_gt hu₂) (ha (hu u hu₁))

end NonnegativeControl
