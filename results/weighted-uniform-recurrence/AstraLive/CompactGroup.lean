import AstraLive.Orbit
import Mathlib.Analysis.SpecificLimits.Basic

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

theorem delay {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    {K : Set α} (hk : IsCompact K) (x : β) (P : α → β → ℕ → Prop)
    (h : ∀ a ∈ K, ∃ j, ∀ᶠ u : α × β in 𝓝 (a,x), P u.1 u.2 j) :
    ∃ g, ∀ᶠ y in 𝓝 x, ∀ a ∈ K, ∃ j ≤ g, P a y j := by
  apply hk.induction_on (p := fun S => ∃ g, ∀ᶠ y in 𝓝 x, ∀ a ∈ S, ∃ j ≤ g, P a y j)
  · exact ⟨0,by simp⟩
  · rintro S U hsu ⟨g,hg⟩
    exact ⟨g,hg.mono fun _ hy a ha => hy a (hsu ha)⟩
  · rintro S U ⟨g,hg⟩ ⟨k,hk'⟩
    refine ⟨max g k,?_⟩
    filter_upwards [hg,hk'] with y hy hz a ha
    rcases ha with hs|hu
    · obtain ⟨j,hj,hp⟩ := hy a hs
      exact ⟨j,hj.trans (le_max_left _ _),hp⟩
    obtain ⟨j,hj,hp⟩ := hz a hu
    exact ⟨j,hj.trans (le_max_right _ _),hp⟩
  intro a ha
  obtain ⟨j,hj⟩ := h a ha
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp hj
  refine ⟨A,mem_nhdsWithin_of_mem_nhds hA,j,?_⟩
  filter_upwards [hB] with y hy b hb
  exact ⟨j,le_rfl,sub (a := (b,y)) ⟨hb,hy⟩⟩

variable (T : X →L[ℂ] X) (x : X)

omit [IsTopologicalAddGroup X] [T2Space X] in
theorem compact_group (hu : ∀ s ∈ factors T x, ‖s‖ = 1) :
    IsCompact (factors T x) ∧ (∀ s ∈ factors T x, s⁻¹ ∈ factors T x) := by
  have hc : IsCompact (factors T x) := by
    apply (isCompact_sphere (0:ℂ) 1).of_isClosed_subset (closed T x)
    intro s hs
    simpa [Metric.mem_sphere] using hu s hs
  refine ⟨hc,fun s hs => ?_⟩
  have sn : s ≠ 0 := norm_ne_zero_iff.mp (by simp [hu s hs])
  obtain ⟨b,hb,φ,hφ,hf⟩ := hc.tendsto_subseq (x := fun n => s^n) (power T x s hs)
  have bn : b ≠ 0 := norm_ne_zero_iff.mp (by simp [hu b hb])
  have hh : Tendsto (fun n => s^(φ (n+1) - (φ n + 1))) atTop (𝓝 (s⁻¹)) := by
    have hp : (fun n => s^(φ (n+1) - (φ n + 1))) =
        (fun n => s^φ (n+1) / (s^φ n * s)) := by
      funext n
      rw [pow_sub₀ s sn (hφ (show n < n+1 by omega)),pow_succ,div_eq_mul_inv]
    rw [hp]
    have h := (hf.comp (tendsto_add_atTop_nat 1)).div (hf.mul_const s) (mul_ne_zero bn sn)
    rw [show b / (b * s) = s⁻¹ by simp [div_mul_eq_div_div,bn]] at h
    exact h
  exact (closed T x).mem_of_tendsto hh (Eventually.of_forall (fun _ => power T x s hs _))

end URec.Annulus
