import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Monochromatic

theorem weighted_pair_estimate {ι : Type*} (P : Finset ι)
    (u v w : ι → ℝ) (D H : ℝ)
    (hu : ∀ i ∈ P, 0 ≤ u i)
    (hv : ∀ i ∈ P, 0 ≤ v i)
    (_hw : ∀ i ∈ P, 0 ≤ w i)
    (_hD : 0 ≤ D) (hH : 0 ≤ H)
    (huv : (∑ i ∈ P, u i * v i) ≤ D ^ 2 / 2)
    (hw2 : (∑ i ∈ P, w i ^ 2) ≤ H) :
    (2 * ∑ i ∈ P, w i * min (u i) (v i)) ^ 2 ≤
      2 * D ^ 2 * H := by
  have hmin : (∑ i ∈ P, (min (u i) (v i)) ^ 2) ≤ D ^ 2 / 2 := by
    refine le_trans (Finset.sum_le_sum ?_) huv
    intro i hi
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (hu i hi) (hv i hi)) (hu i hi)
  have hcs : (∑ i ∈ P, w i * min (u i) (v i)) ^ 2 ≤
      H * (D ^ 2 / 2) := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq P w
      (fun i => min (u i) (v i))).trans ?_
    exact mul_le_mul hw2 hmin
      (Finset.sum_nonneg fun i _ => sq_nonneg _) hH
  linear_combination 4 * hcs

theorem quantitative_absorption (B V x y C : ℝ)
    (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 < C)
    (h₁ : B ≤ C * (x + Real.sqrt (V * y)))
    (h₂ : V ≤ C * (x + B + Real.sqrt (V * y))) :
    B + V ≤ (C + 1) ^ 4 * (x + y) := by
  let A := C * (C + 2)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hBV : B + V ≤ A * (x + Real.sqrt (V * y)) := by
    dsimp [A]
    linear_combination (C + 1) * h₁ + h₂
  have hYoung : 2 * A * Real.sqrt (V * y) ≤ V + A ^ 2 * y := by
    rw [Real.sqrt_mul hV]
    have hs := sq_nonneg (Real.sqrt V - A * Real.sqrt y)
    rw [sub_sq, mul_pow, Real.sq_sqrt hV, Real.sq_sqrt hy] at hs
    linear_combination hs
  calc
    B + V ≤ 2 * A * x + A ^ 2 * y := by
      linear_combination 2 * hBV + hYoung + hB
    _ ≤ (1 + 2 * A + A ^ 2) * (x + y) := by
      linear_combination (1 + A ^ 2) * hx + (1 + 2 * A) * hy
    _ = (C + 1) ^ 4 * (x + y) := by
      dsimp [A]
      ring

end Monochromatic
