import AstraLive.Defs

namespace BlockWeight

theorem largest_prefix {d : ℕ → ℝ} (h : Antitone d) (s : Finset ℕ) :
    ∑ i ∈ s, d i ≤ ∑ i ∈ Finset.range s.card, d i := by
  let t := Finset.range s.card
  let u := s ∩ t
  have hus : u ⊆ s := Finset.inter_subset_left
  have hut : u ⊆ t := Finset.inter_subset_right
  have htcard : t.card = s.card := Finset.card_range _
  have hcard : (s \ u).card = (t \ u).card := by
    rw [Finset.card_sdiff_of_subset hus, Finset.card_sdiff_of_subset hut,
      htcard]
  have hdiff : (∑ i ∈ s \ u, d i) ≤ ∑ i ∈ t \ u, d i := by
    calc
      (∑ i ∈ s \ u, d i) ≤ ∑ _i ∈ s \ u, d s.card := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, hiu⟩ := Finset.mem_sdiff.mp hi
        have hle : s.card ≤ i := by
          apply le_of_not_gt
          intro hlt
          exact hiu (Finset.mem_inter.mpr ⟨his, Finset.mem_range.mpr hlt⟩)
        exact h hle
      _ = ∑ _i ∈ t \ u, d s.card := by
        rw [Finset.sum_const, Finset.sum_const, hcard]
      _ ≤ ∑ i ∈ t \ u, d i := by
        apply Finset.sum_le_sum
        intro i hi
        have hit : i ∈ t := (Finset.mem_sdiff.mp hi).1
        have hlt : i < s.card := Finset.mem_range.mp hit
        exact h hlt.le
  have hsum := add_le_add hdiff (le_refl (∑ i ∈ u, d i))
  rw [Finset.sum_sdiff hus, Finset.sum_sdiff hut] at hsum
  exact hsum

end BlockWeight
