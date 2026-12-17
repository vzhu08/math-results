import AstraLive.CompactGroup

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

omit [IsTopologicalAddGroup X] [T2Space X] in
theorem correct (T : X →L[ℂ] X) (x : X) {K : Set ℂ} (hk : IsCompact K)
    (hn : 0 ∉ K) (h : visits K T x) (hi : ∀ s ∈ factors T x, s⁻¹ ∈ factors T x) :
    Recurs T x := by
  intro U hu
  obtain ⟨V,hv,vo,xv⟩ := mem_nhds_iff.mp hu
  let P (a : ℂ) (y : X) (j : ℕ) :=
    a⁻¹ • y ∈ closure (orbit T x) → T^[j] (a⁻¹ • y) ∈ U
  have localHit (a : ℂ) (ha : a ∈ K) :
      ∃ j, ∀ᶠ u : ℂ × X in 𝓝 (a,x), P u.1 u.2 j := by
    have na : a ≠ 0 := fun e => hn (e ▸ ha)
    have cf : ContinuousAt (fun u : ℂ × X => u.1⁻¹ • u.2) (a,x) :=
      (continuous_fst.continuousAt.inv₀ na).smul continuous_snd.continuousAt
    by_cases hx : a⁻¹ • x ∈ closure (orbit T x)
    · have ah : a • x ∈ closure (orbit T x) := by
        have := hi a⁻¹ hx
        rw [inv_inv] at this
        exact this
      have v : (fun y : X => a⁻¹ • y) ⁻¹' V ∈ 𝓝 (a • x) := by
        apply (show Continuous (fun y : X => a⁻¹ • y) by fun_prop).continuousAt.preimage_mem_nhds
        rw [inv_smul_smul₀ na]
        exact vo.mem_nhds xv
      obtain ⟨_,hw,⟨j,rfl⟩⟩ := mem_closure_iff_nhds.mp ah _ v
      have h' : T^[j] (a⁻¹ • x) ∈ V := by rw [comm]; exact hw
      refine ⟨j,?_⟩
      have hc : ContinuousAt (fun u : ℂ × X => T^[j] (u.1⁻¹ • u.2)) (a,x) :=
        (T.continuous.iterate j).continuousAt.comp cf
      filter_upwards [hc.preimage_mem_nhds (vo.mem_nhds h')] with u he _
      exact hv he
    refine ⟨0,?_⟩
    filter_upwards [cf.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)] with u he hy
    exact (he hy).elim
  obtain ⟨g,hg⟩ := delay hk x P localHit
  obtain ⟨d,hd⟩ := h _ hg
  refine ⟨d+g,fun m => ?_⟩
  obtain ⟨i,a,ha,hit⟩ := hd m
  obtain ⟨j,hj,done⟩ := hit a ha
  have na : a ≠ 0 := fun e => hn (e ▸ ha)
  unfold P at done
  rw [inv_smul_smul₀ na] at done
  have hh := done (inside T x _)
  rw [← Function.iterate_add_apply] at hh
  refine ⟨⟨i.val+j,by omega⟩,?_⟩
  change T^[m+(i.val+j)] x ∈ U
  rw [show m+(i.val+j) = j+(m+i.val) by omega]
  exact hh

end URec.Annulus
