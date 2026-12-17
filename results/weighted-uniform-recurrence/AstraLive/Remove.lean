import AstraLive.Norm
import AstraLive.Delay

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

theorem group (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) {K : Set ℂ}
    (hk : IsCompact K) (hn : 0 ∉ K) (h : visits K T x) :
    IsCompact (factors T x) ∧ 1 ∈ factors T x ∧
    (∀ s ∈ factors T x, ‖s‖ = 1 ∧ s⁻¹ ∈ factors T x) ∧
    (∀ s ∈ factors T x, ∀ t ∈ factors T x, s*t ∈ factors T x) := by
  have hu := unit_norm T x hx hk hn h
  obtain ⟨hc,hi⟩ := compact_group T x hu
  exact ⟨hc,one T x,fun s hs => ⟨hu s hs,hi s hs⟩,times T x⟩

theorem remove (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) {K : Set ℂ}
    (hk : IsCompact K) (hn : 0 ∉ K) (h : visits K T x) : Recurs T x := by
  have f := (group T x hx hk hn h).2.2.1
  exact correct T x hk hn h (fun s hs => (f s hs).2)

theorem thick_removal (w : ℕ → ℂ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (he : thick {n | w n = 0 ∨ (a ≤ ‖w n‖ ∧ ‖w n‖ ≤ b)})
    (T : X →L[ℂ] X) (x : X) (h : WRec w T x) : Recurs T x := by
  by_cases hx : x = 0
  · subst x
    intro U hu
    have h0 (n : ℕ) : T^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    exact ⟨0,fun m => ⟨0,by simp only [h0]; exact mem_of_mem_nhds hu⟩⟩
  let K := {s : ℂ | a ≤ ‖s‖ ∧ ‖s‖ ≤ b}
  have hk : IsCompact K := by
    have hclosed : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
    apply (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed
    intro s hs
    have hsb : ‖s‖ ≤ b := hs.2
    simpa [Metric.mem_closedBall] using hsb
  have hn : 0 ∉ K := by
    intro h0
    exact ha.not_ge (by simpa using h0.1)
  apply remove T x hx hk hn
  intro U hu
  obtain ⟨d,hd⟩ := h _ (inter_mem hu (compl_singleton_mem_nhds hx))
  obtain ⟨g,hg⟩ := he d
  refine ⟨g+d,fun m => ?_⟩
  obtain ⟨i,hi⟩ := hg m
  obtain ⟨j,hj⟩ := hd (m+i.val)
  have sub : w (m+i.val+j.val) ∈ K := by
    rcases hi j with e|e
    · have hne : w (m+i.val+j.val) • T^[m+i.val+j.val] x ≠ 0 := hj.2
      simp [e] at hne
    exact e
  refine ⟨⟨i.val+j.val,by omega⟩, w (m+i.val+j.val),sub,?_⟩
  change w _ • T^[m+(i.val+j.val)] x ∈ U
  rw [← Nat.add_assoc]
  exact hj.1

end URec.Annulus
