import AstraLive.Defs

namespace Prescribed

theorem oneHot {D : Type} [Fintype D] [DecidableEq D] (a : D → ℕ)
    (h : ∑ i, a i = 1) : ∃ d : D, ∀ i : D, a i = if i = d then 1 else 0 := by
  have hex : ∃ d : D, a d ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    have hz : ∑ i, a i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact Classical.byContradiction fun hi => hn ⟨i, hi⟩
    exact Nat.one_ne_zero (h.symm.trans hz)
  obtain ⟨d, hd⟩ := hex
  have hs : (∑ i ∈ Finset.univ.erase d, a i) + a d = 1 :=
    (Finset.sum_erase_add Finset.univ a (Finset.mem_univ d)).trans h
  have hd1 : a d = 1 := by
    refine Nat.le_antisymm ?_ (Nat.pos_of_ne_zero hd)
    calc
      a d ≤ (∑ i ∈ Finset.univ.erase d, a i) + a d := Nat.le_add_left _ _
      _ = 1 := hs
  have hrest : (∑ i ∈ Finset.univ.erase d, a i) = 0 := by
    rw [hd1] at hs
    exact Nat.add_right_cancel (hs.trans (Nat.zero_add 1).symm)
  refine ⟨d, fun i => ?_⟩
  by_cases hi : i = d
  · rw [if_pos hi, hi, hd1]
  · rw [if_neg hi]
    have hm : i ∈ Finset.univ.erase d :=
      Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    refine Nat.le_antisymm ?_ (Nat.zero_le _)
    calc
      a i ≤ (∑ j ∈ (Finset.univ.erase d).erase i, a j) + a i :=
        Nat.le_add_left _ _
      _ = 0 := (Finset.sum_erase_add _ a hm).trans hrest

end Prescribed
