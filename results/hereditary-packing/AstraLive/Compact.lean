import AstraLive.Defs

open Finset Filter Topology
namespace FamilyPacking

theorem coherence (F : Set (Finset ℕ)) (E : ℕ → Finset ℕ) (he : ∀ j, E j ∈ F)
    (h : ∀ k, ∃ w, Good F w ∧ cost E w k ≤ 1/2) :
    ∃ w, Good F w ∧ ∀ k, cost E w k ≤ 1/2 := by
  have hsum (s : Finset ℕ) :
      Continuous (fun w : ℕ → ℝ => ∑ i ∈ s, w i) := by
    fun_prop
  have hgood : {w | Good F w} =
      Set.Icc (0 : ℕ → ℝ) 1 ∩
        ⋂ s ∈ F, {w : ℕ → ℝ | ∑ i ∈ s, w i ≤ 1} := by
    ext w
    simp only [Good, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hcompact : IsCompact {w | Good F w} := by
    rw [hgood]
    apply isCompact_Icc.inter_right
    refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
    exact isClosed_le (hsum s) continuous_const
  have hmono {w : ℕ → ℝ} (hw : Good F w) : Monotone (cost E w) := by
    apply monotone_nat_of_le_succ
    intro k
    unfold cost
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hw.2 (E k) (he k)))
  let U : ℕ → Set (ℕ → ℝ) := fun k => {w | 1/2 < cost E w k}
  have hopen (k : ℕ) : IsOpen (U k) := by
    have hc : Continuous (fun w : ℕ → ℝ => cost E w k) := by
      unfold cost
      fun_prop
    exact isOpen_lt continuous_const hc
  by_contra hnone
  have hcover : {w | Good F w} ⊆ ⋃ k, U k := by
    intro w hw
    by_contra hmiss
    apply hnone
    refine ⟨w, hw, fun k => le_of_not_gt ?_⟩
    intro hk
    exact hmiss (Set.mem_iUnion.mpr ⟨k, hk⟩)
  obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover U hopen hcover
  obtain ⟨w, hw, hbound⟩ := h (t.sup id)
  have hwcover : w ∈ ⋃ k ∈ t, U k := ht hw
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hwcover
  obtain ⟨hkt, hkw⟩ := Set.mem_iUnion.mp hk
  have hle : k ≤ t.sup id := Finset.le_sup (f := id) hkt
  exact (not_lt_of_ge ((hmono hw hle).trans hbound)) hkw

lemma extend {F : Set (Finset ℕ)} (hF : Family F) {E : ℕ → Finset ℕ} {k : ℕ}
    (h : Fits F E k) : ∃ w, Good F w ∧ cost E w k ≤ 1/2 := by
  classical
  let U := (range k).biUnion E
  obtain ⟨w, hw, hf, hc⟩ := h
  let v (i : ℕ) := if i ∈ U then w i else 0
  have hv (i : ℕ) : v i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold v
    split
    · exact hw i ‹_›
    · simp
  refine ⟨v, ⟨⟨fun i => (hv i).1, fun i => (hv i).2⟩, ?_⟩, ?_⟩
  · intro s hs
    change ∑ i ∈ s, (if i ∈ U then w i else 0) ≤ 1
    rw [← sum_filter]
    exact hf _ (hF.lower hs (filter_subset _ _)) (fun _ hi => (mem_filter.mp hi).2)
  · apply le_trans _ hc
    apply le_of_eq
    unfold cost
    refine sum_congr rfl fun j hj => congrArg (fun x : ℝ => 1-x) ?_
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ∈ U := mem_biUnion.mpr ⟨j, hj, hi⟩
    simp [v, hi']

end FamilyPacking
