import AstraLive.Model
import AstraLive.Solution

noncomputable section
open Finset Filter Topology
namespace FibSums

private theorem far {i j : ℕ} {d e : ℤ} (hd : 0 ≤ d ∧ d ≤ 3)
    (he : 0 ≤ e ∧ e ≤ 3) (h : f i - d = f j - e) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · have := fib_gap hl
    omega
  · exact hl
  have := fib_gap hl
  omega

theorem block_count {n : ℕ} (hn : 4 ≤ n) : (block n).card = n + 8 := by
  have hc : (ends n).card = 4 := by
    unfold ends
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp only [mem_insert, mem_singleton]; omega
  have hf : (fringe n).card = 8 := by
    unfold fringe
    rw [card_image_iff.mpr, card_product, hc, show ({2,3} : Finset ℤ).card = 2 by decide]
    · rintro ⟨i, d⟩ hi ⟨j, e⟩ hj he
      simp only [mem_coe, mem_product, mem_insert, mem_singleton] at hi hj
      change f i - d = f j - e at he
      have hij := far (by omega) (by omega) he
      subst j
      exact Prod.ext rfl (show d = e by omega)
  unfold block
  rw [card_union_of_disjoint, hf, card_image_of_injective _ fib_inj, card_range]
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨⟨j, d⟩, hd, he⟩ := mem_image.mp hy
  simp only [mem_product, mem_insert, mem_singleton] at hd
  change f j - d = f i at he
  have hj := far (i := j) (j := i) (d := d) (e := 0) (by omega) (by omega) (by omega)
  subst j
  omega

theorem total_count {n : ℕ} (hn : 4 ≤ n) : (exampleSet n).card = 2 * n + 24 := by
  have hc : ∀ x ∈ core, -4 ≤ x ∧ x ≤ 10 ∧ x ≠ 0 := by
    intro x hx
    simp only [core, mem_insert, mem_singleton] at hx
    omega
  have hz : 0 ∉ base n := by
    rw [base_spec]
    rintro (h | h | h)
    · exact (hc _ h).2.2 rfl
    · have := (near_fib hn h).1
      omega
    · have := (near_fib hn h).1
      omega
  have hd : Disjoint (block n) ((block n).image (fun x => 6 - x)) := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    have := (near_fib hn hx).1
    have := (near_fib hn hy).1
    omega
  have hd' : Disjoint core (block n ∪ (block n).image (fun x => 6 - x)) := by
    rw [disjoint_left]
    intro x hx h
    have := hc _ hx
    rcases mem_union.mp h with h | h
    · have := (near_fib hn h).1
      omega
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    have := (near_fib hn hy).1
    omega
  rw [exampleSet, card_insert_of_notMem hz, base, card_union_of_disjoint hd',
    card_union_of_disjoint hd, card_image_of_injective _ (by intro x y h; dsimp at h; omega),
    block_count hn, show core.card = 7 by decide]
  omega

private theorem in_core {x : ℤ} (hx : x ∈ core) (h : IsFib x) : x = 3 ∨ x = 8 := by
  obtain ⟨i, rfl⟩ := h
  simp only [core, mem_insert, mem_singleton] at hx
  by_cases hi : 7 ≤ i
  · have := Nat.fib_mono hi
    have h7 : Nat.fib 7 = 13 := by decide
    omega
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hx <;> decide

private theorem no_offset {i : ℕ} {d : ℤ} (hd : 2 ≤ d ∧ d ≤ 3) :
    ¬ IsFib (f i - d) := by
  rintro ⟨j, hj⟩
  by_cases h : j < 12
  · have := Nat.fib_mono (show j ≤ 11 by omega)
    have he : Nat.fib 11 = 89 := by decide
    have := fib_large i
    omega
  have he : f i - d = f (j - 12) - 0 := by
    rw [sub_zero, hj]
    unfold f
    rw [Nat.sub_add_cancel (by omega : 12 ≤ j)]
  have he' := far (by omega) (by omega) he
  rw [← he'] at he
  omega

theorem fib_count {n : ℕ} (hn : 4 ≤ n) : (fibPart (exampleSet n)).card = n + 3 := by
  classical
  have heq : fibPart (exampleSet n) = ({0, 3, 8} : Finset ℤ) ∪ (range n).image f := by
    ext x
    rw [fibPart, mem_filter, exampleSet, mem_insert, base_spec, mem_union]
    constructor
    · rintro ⟨rfl | hx | hx | hx, hf⟩
      · simp
      · rcases in_core hx hf with rfl | rfl <;> simp
      · obtain ⟨i, hi, rfl | ⟨_, rfl | rfl⟩⟩ := (block_spec hn).mp hx
        · exact Or.inr (mem_image_of_mem f (mem_range.mpr hi))
        · exact (no_offset (by decide) hf).elim
        exact (no_offset (by decide) hf).elim
      obtain ⟨i, rfl⟩ := hf
      have := (near_fib hn hx).1
      omega
    rintro (hx | hx)
    · simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨Or.inl rfl, 0, by decide⟩
      · exact ⟨Or.inr (Or.inl (by decide)), 4, by decide⟩
      · exact ⟨Or.inr (Or.inl (by decide)), 6, by decide⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact ⟨Or.inr (base_spec.mp (include_f (mem_range.mp hi))), i + 12, rfl⟩
  rw [heq, card_union_of_disjoint, show ({0, 3, 8} : Finset ℤ).card = 3 by decide,
    card_image_of_injective _ fib_inj, card_range, add_comm]
  rw [disjoint_left]
  intro x hx h
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  simp only [mem_insert, mem_singleton] at hx
  have := fib_large i
  omega

end FibSums
