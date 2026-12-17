import AstraLive.Incidence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace FibSums.Lacunary

open Finset
noncomputable section
open scoped Classical

/-- A bound on common neighbors gives an explicit square bound, with
ordered incidences throughout. -/
theorem codegrees (B : Finset ℝ) (f : ℝ → ℝ) (D : Set ℝ) (L : ℕ)
    (hc : ∀ x ∈ B, ∀ z ∈ B, x ≠ z →
      (B.filter (fun y => x + f y ∈ D ∧ z + f y ∈ D)).card ≤ L) :
    (hits B f D).card^2 ≤ (L+1)*B.card^3 := by
  let A (x y : ℝ) : ℕ := if x + f y ∈ D then 1 else 0
  let deg (y) := ∑ x ∈ B, A x y
  have ed : (hits B f D).card = ∑ y ∈ B, deg y := by
    rw [hits,card_filter,sum_product,sum_comm]
  have pair (x z) (hx : x ∈ B) (hz : z ∈ B) :
      ∑ y ∈ B, A x y * A z y ≤ L + if x = z then B.card else 0 := by
    have he : ∑ y ∈ B, A x y * A z y =
        (B.filter (fun y => x + f y ∈ D ∧ z + f y ∈ D)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro y _
      by_cases h : x + f y ∈ D <;> simp [A,h]
    rw [he]
    by_cases h : x = z
    · rw [ite_eq_left h]
      exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    rw [ite_eq_right h,add_zero]
    exact hc _ hx _ hz h
  have two : ∑ y ∈ B, deg y^2 ≤ (L+1)*B.card^2 := by
    have e (y) : deg y^2 = ∑ x ∈ B, ∑ z ∈ B, A x y * A z y := by
      simp only [deg,sq,sum_mul_sum]
    simp_rw [e]
    rw [sum_comm]
    calc
      _ ≤ ∑ x ∈ B, ∑ z ∈ B, (L + if x = z then B.card else 0) := by
        apply sum_le_sum
        intro x hx
        rw [sum_comm]
        exact sum_le_sum fun z hz => pair x z hx hz
      _ = _ := by
        have h (x) (hx : x ∈ B) :
            ∑ z ∈ B, (L + if x = z then B.card else 0) = B.card*L + B.card := by
          rw [sum_add_distrib]
          simp [hx]
        rw [sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id]
        ring
  rw [ed]
  calc
    _ ≤ B.card * ∑ y ∈ B, deg y^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ)) deg
    _ ≤ _ := (Nat.mul_le_mul_left B.card two).trans_eq (by ring)

end
end FibSums.Lacunary
