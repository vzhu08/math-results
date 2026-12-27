import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Basic

theorem OrbitWidth.flagTable
    (b m : ℕ) (hb : 0 < b) (hm : 0 < m) :
    let V := fun (i j k : ℕ) =>
      (b : ℤ) * m - 1 - (b : ℤ) * k + i -
        (if k = 0 ∧ j < i then (b : ℤ) * m else 0)
    (∀ i j k : ℕ, i < b → j < b → k < m →
      V (i + 1) j k - V i j k =
        1 - (if k = 0 ∧ j = i then (b : ℤ) * m else 0)) ∧
    (∀ j k : ℕ, j < b → k < m →
      V b j k = V 0 j ((k + m - 1) % m)) ∧
    (∀ i j j' k : ℕ, i < b → j < b → j' < b → k < m →
      j / Nat.gcd i b = j' / Nat.gcd i b → V i j k = V i j' k) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j k _ _ _
    by_cases hk : k = 0
    · simp only [hk, true_and]
      split <;> split <;> split <;> omega
    · simp only [hk, false_and, ite_false]
      omega
  · intro j k hj hk
    cases k with
    | zero =>
      rw [Nat.zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega),
        Int.ofNat_sub hm, Int.mul_sub]
      simp only [Int.natCast_zero, Int.natCast_one, Int.mul_zero, Int.mul_one,
        hj, and_self, ite_true, Nat.not_lt_zero, and_false, ite_false]
      omega
    | succ k =>
      rw [show k.succ + m - 1 = k + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show k < m by omega)]
      simp only [Nat.succ_ne_zero, false_and, ite_false, Nat.not_lt_zero, and_false,
        Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
  · intro i j j' k _ _ _ _ he
    have hp := Nat.gcd_pos_of_pos_right i hb
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left i b
    have hcut (a : ℕ) : a < i ↔ a / Nat.gcd i b < t := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm t, ← ht]
    simp only [hcut, he]
