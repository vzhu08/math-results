import AstraLive.GrowthSteps

namespace NonnegativeControl

theorem build_filter (S : Finset ℂ) (n : ℕ) (u : ℂ) (hu : u ∈ S) (hu0 : 0 ≤ u.im) :
    ∃ (r : ℝ) (L : List ℂ), u ∉ L ∧ (L ++ [u]).Pairwise (fun a b => a.im ≤ b.im) ∧
      (r : ℂ) ∈ L ∧ ∀ z ∈ S, z ≠ u → z.im ≤ u.im → n < L.count z := by
  let r := S.sup' ⟨u,hu⟩ Complex.re + 1
  have hru : u ≠ (r:ℂ) := by
    intro h
    have he : u.re = r := congrArg Complex.re h
    have hr := Finset.le_sup' Complex.re hu
    unfold r at he
    linarith
  let T := S.filter (fun z => z ≠ u ∧ z.im ≤ u.im)
  let B := (r:ℂ) :: T.toList.flatMap (fun z => List.replicate (n+1) z)
  let cmp := fun a b : ℂ => decide (a.im ≤ b.im)
  have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ h h' => h.trans h'
  have ht' : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => le_total a.im b.im
  have hs : (B.mergeSort cmp).Pairwise (fun a b => a.im ≤ b.im) := by
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort ht ht' B
  have hL := List.mergeSort_perm B cmp
  have hm (z : ℂ) (hz : z ∈ B.mergeSort cmp) : z ≠ u ∧ z.im ≤ u.im := by
    rcases List.mem_cons.mp (hL.mem_iff.mp hz) with hr | ht
    · subst z
      exact ⟨hru.symm, by simpa using hu0⟩
    obtain ⟨w,hw,hzw⟩ := List.mem_flatMap.mp ht
    rw [(List.mem_replicate.mp hzw).2]
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
  refine ⟨r, B.mergeSort cmp, fun h => (hm _ h).1 rfl, ?_,
    hL.mem_iff.mpr List.mem_cons_self, ?_⟩
  · refine List.pairwise_append.mpr ⟨hs, by simp, fun z hz b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact (hm z hz).2
  · intro z hz hne hi
    have hmem : z ∈ T.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hz,hne,hi⟩)
    obtain ⟨s,t,hst⟩ := List.append_of_mem hmem
    rw [hL.count_eq]
    simp only [B, hst, List.flatMap_append, List.flatMap_cons, List.count_cons,
      List.count_append, List.count_replicate, beq_self_eq_true, ite_true]
    omega

end NonnegativeControl
