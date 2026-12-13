import AstraLive.Counts
import AstraLive.Restricted
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-! In the strict cone, the child determines both its parent and its digit. -/

open Finset
namespace Spine.Lower

def strict (p : ℕ × ℕ) : Prop := p.2 < p.1 ∧ p.1 < 2 * p.2

def represented (p : ℕ × ℕ) : Prop := ∃ l, small l ∧ pair l = p

def D (p : ℕ × ℕ) := 11 * p.1 + 5 * p.2

def child (z : (ℕ × ℕ) × ℕ) := step z.2 z.1

private theorem separated {p q : ℕ × ℕ} (hp : strict p) (hq : strict q)
    {a b : ℕ} (hab : a < b) (he : p.2 = q.2) :
    2^a * p.1 < 2^b * q.1 := by
  calc
    _ < 2^a * (2 * p.2) := Nat.mul_lt_mul_of_pos_left hp.2 (by positivity)
    _ = 2^(a+1) * q.2 := by rw [he, pow_succ, Nat.mul_assoc]
    _ ≤ 2^b * q.2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hab)
    _ ≤ _ := Nat.mul_le_mul_left _ hq.1.le

theorem recover {p q : ℕ × ℕ} (hp : strict p) (hq : strict q)
    {a b : ℕ} (h : step a p = step b q) : (p, a) = (q, b) := by
  simp only [step, Prod.mk.injEq] at h
  have he : p.2 = q.2 := by omega
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (ne_of_lt (separated hp hq hlt he) h.2).elim
  · exact Prod.ext (Prod.ext (Nat.mul_left_cancel (by positivity) h.2) he) rfl
  · exact (ne_of_lt (separated hq hp hgt he.symm) h.2.symm).elim

theorem next_strict {p : ℕ × ℕ} (hp : strict p) (a : ℕ) :
    strict (step a p) ∧ 3 < (step a p).1 := by
  have := Nat.le_mul_of_pos_left p.1 (show 0 < 2^a by positivity)
  unfold strict at *
  simp only [step]
  omega

theorem next_rep {p : ℕ × ℕ} (hp : represented p) {a : ℕ} (ha : a ≤ 4) :
    represented (step a p) := by
  obtain ⟨l, h, rfl⟩ := hp
  refine ⟨a :: l, ⟨by simp, ?_⟩, pair_cons a l⟩
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact h.2 b hb

theorem next_size {p : ℕ × ℕ} (hp : strict p) {a : ℕ} (ha : a ≤ 4) :
    (step a p).1 + (step a p).2 ≤ 3 * D p := by
  have h := Nat.mul_le_mul_right p.1 (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  simp only [step, D]
  unfold strict at hp
  omega

theorem count_pair {N : ℕ} {p : ℕ × ℕ} (hr : represented p)
    (hp : strict p) (hu : p.1 + p.2 ≤ N) :
    (p.1, p.1 + p.2) ∈ restricted N ×ˢ restricted N := by
  classical
  obtain ⟨l, hl, h⟩ := hr
  obtain ⟨l', hl', h'⟩ := next_rep (p := p) ⟨l, hl, h⟩ (Nat.zero_le 4)
  unfold strict at hp
  apply mem_product.mpr
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, l, hl, ?_⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hu⟩, l', hl', ?_⟩⟩
  · exact congrArg Prod.fst h
  · simpa only [pair, step, pow_zero, one_mul] using congrArg Prod.fst h'

end Spine.Lower
