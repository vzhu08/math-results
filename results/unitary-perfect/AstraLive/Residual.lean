import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The invariant after an arbitrary subset of components, including the power of two,
has been selected. We keep the unknown list in the proof, never in the computation. -/

namespace Unitary

def limit : ℕ := 10 ^ 100

def Known (n : ℕ) : Prop :=
  n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 ∨ n = 146361946186458562560000

def Component (x : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ x = p ^ e

theorem Component.one_lt {x} (h : Component x) : 1 < x := by
  obtain ⟨p, e, hp, he, rfl⟩ := h
  exact one_lt_pow₀ hp.one_lt he.ne'

def succs (xs : List ℕ) : ℕ := (xs.map Nat.succ).prod

@[simp] theorem succs_cons (c : ℕ) (xs : List ℕ) :
    succs (c :: xs) = (c+1)*succs xs := by simp [succs]

@[simp] theorem succs_nil : succs [] = 1 := rfl

theorem prod_le_succs (xs : List ℕ) : xs.prod ≤ succs xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons c xs ih =>
    rw [List.prod_cons, succs_cons]
    exact Nat.mul_le_mul (Nat.le_succ _) ih

theorem prod_pos {xs : List ℕ} (h : ∀ c ∈ xs, Component c) : 0 < xs.prod := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons c xs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (lt_trans Nat.zero_lt_one (h _ (by simp)).one_lt)
      (ih fun x hx => h _ (by simp [hx]))

theorem cop_prod {c : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, Nat.Coprime c x) :
    Nat.Coprime c xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (h _ (by simp)).mul_right (ih fun y hy => h _ (by simp [hy]))

structure Rest (m u b l : ℕ) (xs : List ℕ) : Prop where
  mpos : 0 < m
  upos : 0 < u
  bpos : 0 < b
  reduced : Nat.Coprime b u
  size : m * xs.prod ≤ limit
  balance : u * xs.prod = b * succs xs
  cop : Nat.Coprime m xs.prod
  pairs : xs.Pairwise Nat.Coprime
  comp : ∀ x ∈ xs, Component x
  odd : ∀ x ∈ xs, x % 2 = 1
  floor : ∀ x ∈ xs, l ≤ x

def Closed (m u b l : ℕ) : Prop :=
  ∀ xs, Rest m u b l xs → Known (m * xs.prod)

namespace Rest

variable {m u b l c : ℕ} {xs ys : List ℕ}

theorem pos (h : Rest m u b l xs) : 0 < xs.prod := prod_pos h.comp

theorem divides (h : Rest m u b l xs) : b ∣ xs.prod :=
  h.reduced.dvd_of_dvd_mul_left ⟨_, h.balance⟩

theorem budget (h : Rest m u b l xs) : m * b ≤ limit :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd h.pos h.divides)) h.size

theorem disjoint (h : Rest m u b l xs) : Nat.Coprime m b :=
  h.cop.coprime_dvd_right h.divides

theorem perm (h : Rest m u b l xs) (e : xs.Perm ys) : Rest m u b l ys := by
  have hs : succs xs = succs ys := (e.map Nat.succ).prod_eq
  refine ⟨h.mpos, h.upos, h.bpos, h.reduced, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e.prod_eq]; exact h.size
  · rw [← e.prod_eq, ← hs]; exact h.balance
  · rw [← e.prod_eq]; exact h.cop
  · exact (e.pairwise_iff Nat.Coprime.symm).mp h.pairs
  · exact fun x hx => h.comp x (e.mem_iff.mpr hx)
  · exact fun x hx => h.odd x (e.mem_iff.mpr hx)
  · exact fun x hx => h.floor x (e.mem_iff.mpr hx)

theorem price (h : Rest m u b l (c :: xs)) : b * (c+1) ≤ u * c := by
  have eq := h.balance
  rw [List.prod_cons, succs_cons, ← mul_assoc, ← mul_assoc] at eq
  apply Nat.le_of_mul_le_mul_right _ (prod_pos fun x hx => h.comp x (List.mem_cons_of_mem _ hx))
  exact (Nat.mul_le_mul_left _ (prod_le_succs xs)).trans_eq eq.symm

theorem nonempty (h : Rest m u b l (c :: xs)) : b < u ∧ u % 2 = 0 := by
  have hp := h.price
  have ho := h.odd c (by simp)
  have hd : 2 ∣ c+1 := by omega
  have eq := h.balance
  rw [succs_cons] at eq
  have hz : 2 ∣ u * (c::xs).prod :=
    eq.symm ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
  have hn : ¬ 2 ∣ (c::xs).prod := by
    have hc : Nat.Coprime 2 (c::xs).prod := cop_prod fun x hx =>
      Nat.prime_two.coprime_iff_not_dvd.mpr (by have := h.odd x hx; omega)
    exact Nat.prime_two.coprime_iff_not_dvd.mp hc
  constructor
  · by_contra! hu
    have := Nat.mul_le_mul_right c hu
    rw [Nat.mul_succ] at hp
    have := h.bpos
    omega
  · exact Nat.mod_eq_zero_of_dvd ((Nat.prime_two.dvd_mul.mp hz).resolve_right hn)

theorem sharpen (h : Rest m u b l xs) (hu : b < u) :
    Rest m u b (max l ((u-1)/(u-b))) xs := by
  refine { h with floor := fun x hx => max_le (h.floor x hx) ?_ }
  have hc := (h.perm (List.perm_cons_erase hx)).price
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < u-b)]
  rw [Nat.mul_sub, Nat.succ_mul, Nat.succ_mul, mul_comm x u, mul_comm x b]
  rw [Nat.mul_succ] at hc
  omega

end Rest
end Unitary
