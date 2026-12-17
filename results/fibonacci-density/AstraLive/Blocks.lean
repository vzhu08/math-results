import AstraLive.Defs

open Finset
namespace FibSums

lemma fib_step (i : ℕ) : f (i+2) = f i + f (i+1) := by
  unfold f
  rw [show i + 2 + 12 = (i + 12) + 2 by omega, Nat.fib_add_two,
    show i + 1 + 12 = i + 12 + 1 by omega]
  omega

lemma fib_large (i : ℕ) : 144 ≤ f i := by
  have h := Nat.fib_mono (show 12 ≤ i + 12 by omega)
  have h₀ : Nat.fib 12 = 144 := by decide
  unfold f
  omega

lemma fib_gap {i j : ℕ} (h : i < j) : f i + 20 < f j := by
  have h₁ := Nat.fib_mono (show 11 ≤ i + 11 by omega)
  have h₂ := Nat.fib_mono (show i + 11 + 2 ≤ j + 12 by omega)
  rw [Nat.fib_add_two] at h₂
  change Nat.fib (i + 11) + Nat.fib (i + 12) ≤ Nat.fib (j + 12) at h₂
  have h₃ : Nat.fib 11 = 89 := by decide
  unfold f
  omega

lemma fib_inj : Function.Injective f := by
  intro i j h
  rcases lt_trichotomy i j with hi | hi | hi
  · have := fib_gap hi
    omega
  · exact hi
  · have := fib_gap hi
    omega

lemma block_spec {n : ℕ} (hn : 4 ≤ n) {x : ℤ} :
    x ∈ block n ↔ ∃ i < n, x = f i ∨
      (i ∈ ends n ∧ (x = f i - 2 ∨ x = f i - 3)) := by
  simp only [block, fringe, mem_union, mem_image, Prod.exists, mem_product,
    mem_range, mem_insert, mem_singleton]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, d, ⟨hi, hd⟩, rfl⟩)
    · exact ⟨i, hi, Or.inl rfl⟩
    · refine ⟨i, ?_, Or.inr ⟨hi, ?_⟩⟩
      · simp only [ends, mem_insert, mem_singleton] at hi
        omega
      · omega
  · rintro ⟨i, hi, rfl | ⟨he, rfl | rfl⟩⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, 2, ⟨he, Or.inl rfl⟩, rfl⟩
    · exact Or.inr ⟨i, 3, ⟨he, Or.inr rfl⟩, rfl⟩

lemma base_spec {n : ℕ} {x : ℤ} :
    x ∈ base n ↔ x ∈ core ∨ x ∈ block n ∨ 6 - x ∈ block n := by
  simp only [base, mem_union, mem_image]
  have e : (∃ a ∈ block n, 6 - a = x) ↔ 6 - x ∈ block n := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [show 6 - (6 - a) = a by omega]
    · exact fun h => ⟨6 - x, h, by omega⟩
  rw [e]

lemma symm_base {n : ℕ} {x : ℤ} (hx : x ∈ base n) : 6 - x ∈ base n := by
  rw [base_spec] at hx ⊢
  rw [show 6 - (6 - x) = x by omega]
  rcases hx with h | h | h
  · left
    simp only [core, mem_insert, mem_singleton] at h ⊢
    omega
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

lemma from_block {n : ℕ} {x : ℤ} (hx : x ∈ block n) : x ∈ base n :=
  base_spec.mpr (Or.inr (Or.inl hx))

lemma include_f {n i : ℕ} (hi : i < n) : f i ∈ base n :=
  from_block (mem_union_left _ (mem_image_of_mem f (mem_range.mpr hi)))

lemma near_fib {n : ℕ} (hn : 4 ≤ n) {x : ℤ} (hx : x ∈ block n) :
    140 ≤ x ∧ ∃ i, f i - 3 ≤ x ∧ x ≤ f i := by
  obtain ⟨i, _, h⟩ := (block_spec hn).mp hx
  have := fib_large i
  exact ⟨by omega, i, by omega, by omega⟩

lemma separated {n : ℕ} (hn : 4 ≤ n) {x y : ℤ}
    (hx : x ∈ block n) (hy : y ∈ block n) : x + 6 ≠ y := by
  obtain ⟨_, i, hi⟩ := near_fib hn hx
  obtain ⟨_, j, hj⟩ := near_fib hn hy
  rcases lt_trichotomy i j with h | rfl | h
  · have := fib_gap h
    omega
  · omega
  · have := fib_gap h
    omega

lemma no_zero (n : ℕ) (hn : 4 ≤ n) : 0 ∉ sums (base n) := by
  intro h
  simp only [sums, mem_image, Prod.exists, mem_product] at h
  obtain ⟨x, y, ⟨hx, hy⟩, hxy⟩ := h
  rw [base_spec] at hx hy
  rcases hx with a | a | a <;> rcases hy with b | b | b
  · simp only [core, mem_insert, mem_singleton] at a b
    omega
  · have := (near_fib hn b).1
    simp only [core, mem_insert, mem_singleton] at a
    omega
  · have := (near_fib hn b).1
    simp only [core, mem_insert, mem_singleton] at a
    omega
  · have := (near_fib hn a).1
    simp only [core, mem_insert, mem_singleton] at b
    omega
  · have ha := (near_fib hn a).1
    have hb := (near_fib hn b).1
    omega
  · exact separated hn a b (by omega)
  · have := (near_fib hn a).1
    simp only [core, mem_insert, mem_singleton] at b
    omega
  · exact separated hn b a (by omega)
  · have ha := (near_fib hn a).1
    have hb := (near_fib hn b).1
    omega

end FibSums
