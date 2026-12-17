import AstraLive.Coverage
import AstraLive.Counting

open Finset
namespace FibSums

theorem symmetric_extension (E : Finset ℤ) (hne : E.Nonempty)
    (hs : ∀ x ∈ E, 6 - x ∈ E) (h0 : 0 ∉ sums E) (hc : E ⊆ diffs E) :
    (sums (insert 0 E)).card = (diffs (insert 0 E)).card + 1 := by
  have pair_mem (op : ℤ → ℤ → ℤ) (A : Finset ℤ) (x : ℤ) :
      x ∈ (A ×ˢ A).image (fun p => op p.1 p.2) ↔
        ∃ a ∈ A, ∃ b ∈ A, op a b = x := by
    constructor
    · intro hx
      obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_image.mp hx
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      exact ⟨a, ha, b, hb, heq⟩
    · rintro ⟨a, ha, b, hb, heq⟩
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, heq⟩
  have sum_mem (A : Finset ℤ) (x : ℤ) :
      x ∈ sums A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = x :=
    pair_mem (fun a b => a + b) A x
  have diff_mem (A : Finset ℤ) (x : ℤ) :
      x ∈ diffs A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = x :=
    pair_mem (fun a b => a - b) A x
  have hz : (0 : ℤ) ∉ (sums E ∪ E) := by
    intro hx
    rcases mem_union.mp hx with h | h
    · exact h0 h
    · exact h0 ((sum_mem E 0).mpr ⟨0, h, 0, h, by omega⟩)
  have hsum : sums (insert 0 E) = insert 0 (sums E ∪ E) := by
    apply Finset.ext
    intro x
    simp only [sum_mem, mem_insert, mem_union]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl (by omega)
      · rw [zero_add]
        exact Or.inr (Or.inr hb)
      · rw [add_zero]
        exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)
    · rintro (rfl | ⟨a, ha, b, hb, rfl⟩ | hx)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by omega⟩
      · exact ⟨a, Or.inr ha, b, Or.inr hb, rfl⟩
      · exact ⟨x, Or.inr hx, 0, Or.inl rfl, by omega⟩
  have hdiff : (diffs (insert 0 E)).image (fun d => d + 6) = sums E ∪ E := by
    apply Finset.ext
    intro x
    rw [mem_image]
    simp only [diff_mem, sum_mem, mem_insert, mem_union]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hd
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · obtain ⟨t, ht⟩ := hne
        exact Or.inl ⟨t, ht, 6 - t, hs t ht, by omega⟩
      · right
        rw [show (0 : ℤ) - b + 6 = 6 - b by omega]
        exact hs b hb
      · obtain ⟨u, hu, v, hv, huv⟩ := (diff_mem E a).mp (hc ha)
        exact Or.inl ⟨u, hu, 6 - v, hs v hv, by omega⟩
      · exact Or.inl ⟨a, ha, 6 - b, hs b hb, by omega⟩
    · rintro (⟨a, ha, b, hb, rfl⟩ | hx)
      · exact ⟨a - (6 - b), ⟨a, Or.inr ha, 6 - b, Or.inr (hs b hb), rfl⟩,
          by omega⟩
      · exact ⟨0 - (6 - x), ⟨0, Or.inl rfl, 6 - x, Or.inr (hs x hx), rfl⟩,
          by omega⟩
  have hinj : Function.Injective (fun d : ℤ => d + 6) := by
    intro a b hab
    change a + 6 = b + 6 at hab
    omega
  rw [hsum, card_insert_of_notMem hz, ← hdiff, card_image_of_injective _ hinj]

theorem excess_one (n : ℕ) (hn : 4 ≤ n) :
    (sums (exampleSet n)).card = (diffs (exampleSet n)).card + 1 := by
  exact symmetric_extension (base n) ⟨3, core_in (by decide)⟩
    (fun _ h => symm_base h) (no_zero n hn) (covered n hn)

end FibSums
