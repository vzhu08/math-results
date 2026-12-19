import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace RarePatterns

private lemma prefix_sq_le_cube (j : ℕ) :
    (∑ k ∈ range (j + 1), (k : ℝ) ^ 2) ≤ (j : ℝ) ^ 3 := by
  calc
    _ = ∑ k ∈ range j, ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp
    _ ≤ ∑ _k ∈ range j, (j : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h : k + 1 ≤ j := Finset.mem_range.mp hk
      have hc : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
      exact pow_le_pow_left₀ (by positivity) hc 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

private lemma tail_le_cubic (u : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range (N + 1), (k : ℝ) ^ 2 *
      |∑ j ∈ range (N + 1), if k ≤ j then u j else 0|) ≤
      ∑ j ∈ range (N + 1), (j : ℝ) ^ 3 * |u j| := by
  calc
    _ ≤ ∑ k ∈ range (N + 1), ∑ j ∈ range (N + 1),
        if k ≤ j then (k : ℝ) ^ 2 * |u j| else 0 := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        _ ≤ (k : ℝ) ^ 2 *
            (∑ j ∈ range (N + 1), |if k ≤ j then u j else 0|) :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)
        _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : k ≤ j <;> simp [h]
    _ = ∑ j ∈ range (N + 1), ∑ k ∈ range (N + 1),
        if k ≤ j then (k : ℝ) ^ 2 * |u j| else 0 := Finset.sum_comm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjN := Finset.mem_range.mp hj
      have hf : (range (N + 1)).filter (fun k => k ≤ j) = range (j + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.sum_filter, hf, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (prefix_sq_le_cube j) (abs_nonneg _)

private lemma weight_bound (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    a * ((j : ℝ) + 1) ^ 2 ≤
      (j : ℝ) ^ 3 / 2 + a * (8 * a + 1) ^ 2 := by
  rcases le_or_gt (j : ℝ) (8 * a) with h | h
  · have hs : ((j : ℝ) + 1) ^ 2 ≤ (8 * a + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (add_le_add h (le_refl (1 : ℝ))) 2
    exact (mul_le_mul_of_nonneg_left hs ha).trans
      (le_add_of_nonneg_left (by positivity))
  · have hj : (0 : ℝ) < (j : ℝ) := lt_of_le_of_lt (by positivity) h
    have hjn : 0 < j := by exact_mod_cast hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast (show 1 ≤ j from hjn)
    have hd : (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith only [hj1]
    have ha' : 4 * a ≤ (j : ℝ) / 2 := by linarith only [h]
    calc
      _ ≤ a * (2 * (j : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) ha
      _ = 4 * a * (j : ℝ) ^ 2 := by ring
      _ ≤ ((j : ℝ) / 2) * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right ha' (sq_nonneg _)
      _ = (j : ℝ) ^ 3 / 2 := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

private lemma recurrence_step (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (x y : ℝ) :
    ((j : ℝ) + 1) ^ 3 * |y| ≤
      ((j : ℝ) + 1) ^ 2 * |((j : ℝ) + 1) * y - a * x| +
        ((1 / 2 : ℝ) * ((j : ℝ) ^ 3 * |x|) + a * (8 * a + 1) ^ 2 * |x|) := by
  have h := abs_add_le (((j : ℝ) + 1) * y - a * x) (a * x)
  rw [sub_add_cancel, abs_mul ((j : ℝ) + 1) y,
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1), abs_mul a x,
    abs_of_nonneg ha] at h
  calc
    _ = ((j : ℝ) + 1) ^ 2 * (((j : ℝ) + 1) * |y|) := by ring
    _ ≤ ((j : ℝ) + 1) ^ 2 *
        (|((j : ℝ) + 1) * y - a * x| + a * |x|) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ((j : ℝ) + 1) ^ 2 * |((j : ℝ) + 1) * y - a * x| +
        a * ((j : ℝ) + 1) ^ 2 * |x| := by ring
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ((j : ℝ) ^ 3 / 2 + a * (8 * a + 1) ^ 2) * |x| :=
          mul_le_mul_of_nonneg_right (weight_bound a ha j) (abs_nonneg x)
        _ = _ := by ring

theorem weighted_tail (u : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∑ k ∈ range (N + 1), (k : ℝ) ^ 2 *
      |∑ j ∈ range (N + 1), if k ≤ j then u j else 0|) ≤
      2 * (∑ j ∈ range N, ((j : ℝ) + 1) ^ 2 *
        |((j : ℝ) + 1) * u (j + 1) - lam * u j|) +
      2 * lam * (8 * lam + 1) ^ 2 * (∑ j ∈ range (N + 1), |u j|) := by
  let m : ℕ → ℝ := fun j => (j : ℝ) ^ 3 * |u j|
  let d : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ 2 *
    |((j : ℝ) + 1) * u (j + 1) - lam * u j|
  let c : ℝ := lam * (8 * lam + 1) ^ 2
  let r : ℕ → ℝ := fun j => (1 / 2 : ℝ) * m j + c * |u j|
  have hrec :
      (∑ j ∈ range (N + 1), m j) ≤
        (∑ j ∈ range N, d j) +
        ((1 / 2 : ℝ) * (∑ j ∈ range (N + 1), m j) +
          c * (∑ j ∈ range (N + 1), |u j|)) := by
    calc
      _ = ∑ j ∈ range N, m (j + 1) := by
        rw [Finset.sum_range_succ']
        simp [m]
      _ ≤ ∑ j ∈ range N, (d j + r j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        simpa only [m, d, r, c, Nat.cast_add, Nat.cast_one] using
          recurrence_step lam hlam j (u j) (u (j + 1))
      _ = (∑ j ∈ range N, d j) + (∑ j ∈ range N, r j) :=
        Finset.sum_add_distrib
      _ ≤ (∑ j ∈ range N, d j) + (∑ j ∈ range (N + 1), r j) := by
        refine add_le_add le_rfl ?_
        rw [Finset.sum_range_succ]
        apply le_add_of_nonneg_right
        dsimp only [r, m, c]
        positivity
      _ = _ := by
        simp only [r, Finset.sum_add_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range (N + 1), m j := tail_le_cubic u N
    _ ≤ 2 * (∑ j ∈ range N, d j) +
        2 * (c * (∑ j ∈ range (N + 1), |u j|)) := by
      linarith only [hrec]
    _ = _ := by
      dsimp only [c, d]
      ring

end RarePatterns
