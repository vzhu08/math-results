import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Weiss

theorem separation (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (half : ∀ j, a (j+1) = a j / 2) (M N : ℕ)
    (r w : ℕ → ℝ) (hr : ∀ k, 0 < r k) (hw : ∀ k, 0 ≤ w k)
    (mass : (∑ k ∈ Finset.range M, w k) ≤ 1) :
    (∑ k ∈ Finset.range M, w k *
      ∑ j ∈ Finset.range N, r k * a j / ((r k)^2 + (a j)^2)) ≤ 4 ∧
    (∑ j ∈ Finset.range N, a j / a j) = (N : ℝ) ∧
    (∑ j ∈ Finset.range N, a j * a j / (a j + a j)^2) = (N : ℝ) / 4 := by
  have step (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x * y / (x^2 + y^2) ≤ 4 * (x / (x + y / 2) - x / (x + y)) := by
    have hs : 0 < x^2 + y^2 := add_pos (pow_pos hx 2) (pow_pos hy 2)
    have hu : 0 < x + y / 2 := add_pos hx (half_pos hy)
    have hv : 0 < x + y := add_pos hx hy
    have hp : (x + y / 2) * (x + y) ≤ 2 * (x^2 + y^2) := by
      nlinarith only [sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
    calc
      x * y / (x^2 + y^2) ≤ 2 * (x * y) / ((x + y / 2) * (x + y)) := by
        apply (div_le_div_iff₀ hs (mul_pos hu hv)).2
        calc
          _ ≤ x * y * (2 * (x^2 + y^2)) :=
            mul_le_mul_of_nonneg_left hp (mul_pos hx hy).le
          _ = _ := by ring
      _ = 4 * (x / (x + y / 2) - x / (x + y)) := by
        field_simp <;> ring
  have partial_bound (k n : ℕ) :
      (∑ j ∈ Finset.range n, r k * a j / ((r k)^2 + (a j)^2)) ≤
        4 * (r k / (r k + a n) - r k / (r k + a 0)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, half n]
      apply le_trans (add_le_add ih (step (r k) (a n) (hr k) (ha n)))
      exact le_of_eq (by ring)
  have bound (k : ℕ) :
      (∑ j ∈ Finset.range N, r k * a j / ((r k)^2 + (a j)^2)) ≤ 4 := by
    have hone : r k / (r k + a N) ≤ 1 := by
      apply (div_le_iff₀ (add_pos (hr k) (ha N))).2
      rw [one_mul]
      exact le_add_of_nonneg_right (ha N).le
    have hzero : 0 ≤ r k / (r k + a 0) :=
      (div_pos (hr k) (add_pos (hr k) (ha 0))).le
    apply le_trans (partial_bound k N)
    linarith only [hone, hzero]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ k ∈ Finset.range M, w k * 4 := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (bound k) (hw k)
      _ = (∑ k ∈ Finset.range M, w k) * 4 := by
        rw [Finset.sum_mul]
      _ ≤ 4 := by linarith only [mass]
  · calc
      _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact div_self (ha j).ne'
      _ = (N : ℝ) := by simp [nsmul_eq_mul]
  · calc
      _ = ∑ _j ∈ Finset.range N, (1 / 4 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : 0 < a j + a j := add_pos (ha j) (ha j)
        apply (div_eq_div_iff (pow_ne_zero 2 hj.ne') (by norm_num : (4 : ℝ) ≠ 0)).2
        ring
      _ = (N : ℝ) / 4 := by
        simp [nsmul_eq_mul, div_eq_mul_inv]

end Weiss
