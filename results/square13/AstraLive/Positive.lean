import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset
namespace PositiveSquare

theorem inverse_step (m s t z u : ℝ) (ht : t^2 = m + s*t) :
    (z + u*t)*(z + s*u - u*t) = z^2 + s*z*u - m*u^2 := by
  linear_combination -u^2 * ht

theorem moment_step (m s t p q A : ℝ) (ht : t^2 = m + s*t) :
    (A + t)*(p + q*t) = A*p + m*q + (p + (A+s)*q)*t := by
  linear_combination q * ht

theorem determinant {ι : Type} (I : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    0 ≤ (∑ i ∈ I, w i)*(∑ i ∈ I, w i*x i^2) - (∑ i ∈ I, w i*x i)^2 := by
  have h : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, w i*w j*(x i-x j)^2 :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have he : ∀ i j, w i*w j*(x i-x j)^2 =
      (w i*x i^2)*w j + w i*(w j*x j^2) - (2*(w i*x i))*(w j*x j) := by
    intro i j
    ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at h
  nlinarith only [h]

end PositiveSquare
