import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open Finset
open scoped BigOperators

namespace LegendreMoment

theorem partial_moment (m : ℕ) (b x : ℕ → ℝ) (C : ℝ)
    (hm : 0 < m) (hzero : 0 ≤ b 0) (hstart : b 0 < 1)
    (hend : b m = 1)
    (hw : ∀ j ∈ range m, b j < b (j + 1))
    (hlow : ∀ j ∈ range m, (b j + b (j + 1)) / 2 < x j)
    (hhigh : ∀ j ∈ range m, x j < C * ((b j + b (j + 1)) / 2)) :
    1 < (2 * ∑ j ∈ range m, x j * (b (j + 1) - b j)) / (1 - (b 0)^2) ∧
    (2 * ∑ j ∈ range m, x j * (b (j + 1) - b j)) / (1 - (b 0)^2) < C := by
  have hd : 0 < 1 - (b 0)^2 := by
    apply sub_pos.mpr
    rw [sq]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hstart.le hzero)
      (by rw [mul_one]; exact hstart)
  have hsum (a : ℝ) (f : ℕ → ℝ) :
      a * ∑ j ∈ range m, f j = ∑ j ∈ range m, a * f j := by
    suffices ∀ n : ℕ, a * ∑ j ∈ range n, f j = ∑ j ∈ range n, a * f j from
      this m
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]
  let z := fun j : ℕ => (b j + b (j + 1)) / 2
  let w := fun j : ℕ => b (j + 1) - b j
  have hw' : ∀ j ∈ range m, 0 < w j :=
    fun j hj => sub_pos.mpr (hw j hj)
  have ht : 2 * ∑ j ∈ range m, z j * w j = 1 - (b 0)^2 := by
    rw [hsum]
    calc
      _ = ∑ j ∈ range m, ((b (j + 1))^2 - (b j)^2) := by
        apply sum_congr rfl
        intro j _
        dsimp [z, w]
        rw [← mul_assoc, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
          add_comm, ← sq_sub_sq]
      _ = (b m)^2 - (b 0)^2 := by
        suffices ∀ n : ℕ, (∑ j ∈ range n, ((b (j + 1))^2 - (b j)^2)) =
            (b n)^2 - (b 0)^2 from this m
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ih, add_comm, sub_add_sub_cancel]
      _ = _ := by rw [hend, one_pow]
  have hne : (Finset.range m).Nonempty :=
    ⟨0, Finset.mem_range.mpr hm⟩
  have hl : (∑ j ∈ range m, z j * w j) <
      ∑ j ∈ range m, x j * w j := by
    exact sum_lt_sum_of_nonempty hne
      fun j hj => mul_lt_mul_of_pos_right (hlow j hj) (hw' j hj)
  have hu : (∑ j ∈ range m, x j * w j) <
      C * ∑ j ∈ range m, z j * w j := by
    rw [hsum]
    apply sum_lt_sum_of_nonempty hne
    intro j hj
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (hhigh j hj) (hw' j hj)
  constructor
  · apply (lt_div_iff₀ hd).mpr
    rw [one_mul, ← ht]
    exact mul_lt_mul_of_pos_left hl zero_lt_two
  · apply (div_lt_iff₀ hd).mpr
    rw [← ht, mul_left_comm C]
    exact mul_lt_mul_of_pos_left hu zero_lt_two

end LegendreMoment
