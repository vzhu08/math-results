import AstraLive.Blocks

open Finset
namespace FibSums

lemma witness {n : ℕ} {x a b : ℤ} (ha : a ∈ base n) (hb : b ∈ base n)
    (e : a - b = x) : x ∈ diffs (base n) :=
  mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, e⟩

lemma core_in {n : ℕ} {x : ℤ} (hx : x ∈ core) : x ∈ base n :=
  base_spec.mpr (Or.inl hx)

lemma core_covered (n : ℕ) {x : ℤ} (hx : x ∈ core) : x ∈ diffs (base n) := by
  have hc : ∀ y ∈ core, y ∈ diffs core := by decide
  have h := hc x hx
  simp only [diffs, mem_image, Prod.exists, mem_product] at h
  obtain ⟨a, b, ⟨ha,hb⟩,e⟩ := h
  exact witness (core_in ha) (core_in hb) e

/-- Both members of each reflected boundary pair occur as differences.
The forward jumps of the three-cycle are -2, -1 and 3. -/
lemma boundary_covered {n i : ℕ} (hn : 4 ≤ n) (hi : i < n) (he : i ∈ ends n)
    {x : ℤ} (hx : x = f i ∨ x = f i - 2 ∨ x = f i - 3) :
    x ∈ diffs (base n) ∧ 6 - x ∈ diffs (base n) := by
  have a := include_f hi
  have b : f i - 2 ∈ base n :=
    from_block ((block_spec hn).mpr ⟨i, hi, Or.inr ⟨he, Or.inl rfl⟩⟩)
  have c : f i - 3 ∈ base n :=
    from_block ((block_spec hn).mpr ⟨i, hi, Or.inr ⟨he, Or.inr rfl⟩⟩)
  have u : (-2 : ℤ) ∈ base n := core_in (by decide)
  have v : (-1 : ℤ) ∈ base n := core_in (by decide)
  have w : (3 : ℤ) ∈ base n := core_in (by decide)
  rcases hx with rfl | rfl | rfl
  · exact ⟨witness b u (by omega), witness (symm_base c) w (by omega)⟩
  · exact ⟨witness c v (by omega), witness (symm_base a) u (by omega)⟩
  · exact ⟨witness a w (by omega), witness (symm_base b) v (by omega)⟩

lemma block_covered {n : ℕ} (hn : 4 ≤ n) {x : ℤ} (hx : x ∈ block n) :
    x ∈ diffs (base n) ∧ 6 - x ∈ diffs (base n) := by
  obtain ⟨i, hi, h⟩ := (block_spec hn).mp hx
  by_cases he : i ∈ ends n
  · apply boundary_covered hn hi he
    exact h.imp_right And.right
  have eq : x = f i := h.resolve_right (fun ht => he ht.1)
  subst x
  simp only [ends, mem_insert, mem_singleton] at he
  have step := fib_step (i-2)
  rw [show i-2+2 = i by omega, show i-2+1 = i-1 by omega] at step
  constructor
  · exact witness (include_f (show i+2 < n by omega))
      (include_f (show i+1 < n by omega)) (by have := fib_step i; omega)
  · exact witness (symm_base (include_f (show i-1 < n by omega)))
      (include_f (show i-2 < n by omega)) (by omega)

lemma covered (n : ℕ) (hn : 4 ≤ n) : base n ⊆ diffs (base n) := by
  intro x hx
  rcases base_spec.mp hx with h | h | h
  · exact core_covered n h
  · exact (block_covered hn h).1
  · simpa only [show 6 - (6 - x) = x by omega] using (block_covered hn h).2

theorem size_bounds (n : ℕ) :
    (exampleSet n).card ≤ 2 * n + 24 ∧
      ∃ S : Finset ℤ, S ⊆ exampleSet n ∧ S.card = n ∧
        ∀ x ∈ S, ∃ i : ℕ, x = (Nat.fib i : ℤ) := by
  have hc : core.card = 7 := by decide
  have he : (ends n).card ≤ 4 := by
    unfold ends
    have h₁ := card_insert_le (n-2) ({n-1} : Finset ℕ)
    have h₂ := card_insert_le 1 ({n-2,n-1} : Finset ℕ)
    have h₃ := card_insert_le 0 ({1,n-2,n-1} : Finset ℕ)
    rw [card_singleton] at h₁
    omega
  have hfr : (fringe n).card ≤ 8 := by
    unfold fringe
    refine card_image_le.trans ?_
    rw [card_product, show ({2,3} : Finset ℤ).card = 2 by decide]
    omega
  have hi := card_image_of_injective (range n) fib_inj
  rw [card_range] at hi
  have hb : (block n).card ≤ n + 8 :=
    (card_union_le _ _).trans (Nat.add_le_add hi.le hfr)
  constructor
  · refine (card_insert_le 0 (base n)).trans ?_
    have hb' : ((block n).image (fun x => 6 - x)).card ≤ n + 8 :=
      card_image_le.trans hb
    have h₁ := card_union_le (block n) ((block n).image (fun x => 6 - x))
    have h₂ := card_union_le core (block n ∪ (block n).image (fun x => 6 - x))
    unfold base
    omega
  · refine ⟨(range n).image f, ?_, hi, ?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_insert_of_mem (include_f (mem_range.mp hi))
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i+12,rfl⟩

end FibSums
