import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace RareProjection

open Finset

set_option maxHeartbeats 1000000 in
theorem energy {J A I Ω : Type*}
    [Fintype J] [Fintype A] [Fintype I] [Fintype Ω] [DecidableEq I]
    (m : ℕ) (D : J → Finset A) (g : A → I)
    (p : Ω → ℝ) (w : A → Ω → ℝ) (q : I → Ω → ℝ)
    (x : J → A → ℝ) (z : J → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hw : ∀ a o, 0 ≤ w a o)
    (hq : ∀ i o, (∑ a ∈ univ.filter (fun a => g a = i), w a o) ≤ q i o)
    (hd : ∀ j, (D j).card ≤ m)
    (hz : ∀ j, z j ≤ (∑ a ∈ D j, x j a) ^ 2)
    (hx : ∀ a, (∑ j, x j a ^ 2) ≤ ∑ o, p o * (w a o) ^ 2) :
    ∑ j, z j ≤ (m : ℝ) * ∑ o, p o * ∑ i, (q i o) ^ 2 := by
  have row (j : J) : z j ≤ (m : ℝ) * ∑ a, x j a ^ 2 := by
    have cs := sum_mul_sq_le_sq_mul_sq (D j) (fun _ => (1 : ℝ)) (x j)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    refine (hz j).trans (cs.trans ?_)
    apply mul_le_mul (Nat.cast_le.mpr (hd j)) _ (sum_nonneg fun _ _ => sq_nonneg _)
      (Nat.cast_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  have col (o : Ω) : ∑ a, (w a o) ^ 2 ≤ ∑ i, (q i o) ^ 2 := by
    rw [← sum_fiberwise univ g (fun a => (w a o) ^ 2)]
    apply sum_le_sum
    intro i _
    let t := univ.filter (fun a => g a = i)
    have nq : 0 ≤ q i o := (sum_nonneg fun a _ => hw a o).trans (hq i o)
    calc
      _ ≤ ∑ a ∈ t, w a o * q i o := by
        refine sum_le_sum (fun a ha => ?_)
        have h := single_le_sum (f := fun b => w b o) (fun b _ => hw b o) ha
        rw [sq]
        exact mul_le_mul_of_nonneg_left (h.trans (hq i o)) (hw a o)
      _ ≤ _ := by
        rw [← sum_mul, sq]
        exact mul_le_mul_of_nonneg_right (hq i o) nq
  apply (sum_le_sum (fun j _ => row j)).trans
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (sum_le_sum (fun a _ => hx a)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro o _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (col o) (hp o)

end RareProjection
