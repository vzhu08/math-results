import AstraLive.AnnDefs

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]

variable (T : X →L[ℂ] X) (x : X)

theorem comm (a : ℂ) (y : X) (j : ℕ) : T^[j] (a • y) = a • T^[j] y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,map_smul,Function.iterate_succ_apply']

theorem inside (j : ℕ) : T^[j] x ∈ closure (orbit T x) := subset_closure ⟨j,rfl⟩

theorem moves (j : ℕ) {y} (hy : y ∈ closure (orbit T x)) :
    T^[j] y ∈ closure (orbit T x) := by
  have sub : orbit T x ⊆ (T^[j]) ⁻¹' closure (orbit T x) := by
    rintro _ ⟨n,rfl⟩
    exact subset_closure ⟨j+n,Function.iterate_add_apply _ _ _ _⟩
  exact closure_minimal sub (isClosed_closure.preimage (T.continuous.iterate j)) hy

variable [ContinuousSMul ℂ X]

theorem closed : IsClosed (factors T x) :=
  isClosed_closure.preimage (show Continuous (fun s : ℂ => s • x) by fun_prop)

omit [ContinuousSMul ℂ X] in
theorem one : 1 ∈ factors T x := by
  change (1:ℂ) • x ∈ closure (orbit T x)
  rw [one_smul]
  exact inside T x 0

theorem times (s : ℂ) (hs : s ∈ factors T x) (t : ℂ) (ht : t ∈ factors T x) :
    s*t ∈ factors T x := by
  have sub : orbit T x ⊆ (fun y => s • y) ⁻¹' closure (orbit T x) := by
    rintro _ ⟨n,rfl⟩
    change s • T^[n] x ∈ closure (orbit T x)
    rw [← comm]
    exact moves T x _ hs
  change (s*t) • x ∈ closure (orbit T x)
  rw [mul_smul]
  exact closure_minimal sub (isClosed_closure.preimage (by fun_prop)) ht

theorem power (s : ℂ) (hs : s ∈ factors T x) (n : ℕ) : s^n ∈ factors T x := by
  induction n with
  | zero => rw [pow_zero]; exact one T x
  | succ n ih => rw [pow_succ]; exact times T x _ ih _ hs

theorem along {K : Set ℂ} (hk : IsCompact K) (h : visits K T x)
    {D : Set X} (hd : IsClosed D) (hx : D ∈ 𝓝 x) :
    ∃ g : ℕ, ∀ y ∈ closure (orbit T x), ∃ j : Fin (g+1), ∃ a ∈ K, a • T^[j.val] y ∈ D := by
  obtain ⟨g,hg⟩ := h D hx
  refine ⟨g,fun y hy => ?_⟩
  by_contra bad
  have avoid : ∀ᶠ z in 𝓝 y, ∀ j : Fin (g+1), ∀ a ∈ K, a • T^[j.val] z ∉ D := by
    apply eventually_all.mpr
    intro j
    apply hk.eventually_forall_of_forall_eventually
    intro a ha
    have cf : Continuous (fun u : X × ℂ => u.2 • T^[j.val] u.1) :=
      continuous_snd.smul ((T.continuous.iterate _).comp continuous_fst)
    exact cf.continuousAt.preimage_mem_nhds (hd.isOpen_compl.mem_nhds
      (show a • T^[j.val] y ∉ D from fun he => bad ⟨j,a,ha,he⟩))
  obtain ⟨_,hz,⟨n,rfl⟩⟩ := mem_closure_iff_nhds.mp hy _ avoid
  obtain ⟨j,a,ha,hit⟩ := hg n
  exact hz j a ha (by rwa [← Function.iterate_add_apply,Nat.add_comm])

end URec.Annulus
