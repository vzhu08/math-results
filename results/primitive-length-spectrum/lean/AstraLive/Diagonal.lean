import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.NumberTheory.Divisors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SpectralGeometry.Diag

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def diag (u v : ℝ) : Mat := Matrix.of fun i j =>
  if i = j then if i = 0 then u else v else (0 : ℝ)

-- Divide only the first column by the determinant of the eigenbasis.
lemma normalize (a : Mat) (u v p q r s : ℝ)
    (h : p * s - q * r ≠ 0)
    (hu₀ : a 0 0 * p + a 0 1 * r = p * u)
    (hu₁ : a 1 0 * p + a 1 1 * r = r * u)
    (hv₀ : a 0 0 * q + a 0 1 * s = q * v)
    (hv₁ : a 1 0 * q + a 1 1 * s = s * v) :
    ∃ x : Mat, Matrix.det x = 1 ∧ a * x = x * diag u v := by
  let d := p * s - q * r
  refine ⟨!![p / d, q; r / d, s], ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    change p / d * s - q * (r / d) = 1
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← sub_div]
    exact div_self h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag, Matrix.mul_apply, Fin.sum_univ_two, div_mul_eq_mul_div, ← mul_div_assoc,
        ← add_div, hu₀, hu₁, hv₀, hv₁]

lemma diagonalize (a : Mat) (hd : a.det = 1) (u v : ℝ)
    (ht : a 0 0 + a 1 1 = u + v) (hp : u * v = 1) (hne : u ≠ v) :
    ∃ x : Mat, Matrix.det x = 1 ∧ a * x = x * diag u v := by
  rw [Matrix.det_fin_two] at hd
  by_cases hb : a 0 1 = 0
  · by_cases hc : a 1 0 = 0
    · -- A diagonal input may present the two eigenvalues in reverse order.
      rw [hb, zero_mul, sub_zero] at hd
      have hz : (a 0 0 - u) * (a 0 0 - v) = 0 := by
        linear_combination a 0 0 * ht - hd + hp
      rcases mul_eq_zero.mp hz with hz | hz
      · have hu := sub_eq_zero.mp hz
        have hv : a 1 1 = v := by linarith
        exact normalize a u v 1 0 0 1 (by norm_num)
          (by simp [hu]) (by simp [hc]) (by simp [hb]) (by simp [hv])
      · have hv := sub_eq_zero.mp hz
        have hu : a 1 1 = u := by linarith
        exact normalize a u v 0 1 1 0 (by norm_num)
          (by simp [hb]) (by simp [hu]) (by simp [hv]) (by simp [hc])
    · refine normalize a u v (u - a 1 1) (v - a 1 1) (a 1 0) (a 1 0) ?_ ?_ ?_ ?_ ?_
      · rw [← sub_mul, sub_sub_sub_cancel_right]
        exact mul_ne_zero (sub_ne_zero.mpr hne) hc
      · linear_combination u * ht - hd + hp
      · ring
      · linear_combination v * ht - hd + hp
      · ring
  · refine normalize a u v (a 0 1) (a 0 1) (u - a 0 0) (v - a 0 0) ?_ ?_ ?_ ?_ ?_
    · rw [← mul_sub, sub_sub_sub_cancel_right]
      exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
    · ring
    · linear_combination u * ht - hd + hp
    · ring
    · linear_combination v * ht - hd + hp

end SpectralGeometry.Diag

theorem SpectralGeometry.Diagonal :
    let M := Matrix (Fin 2) (Fin 2) ℝ
    let Dg := fun (l : ℝ) (i j : Fin 2) =>
      if i = j then if i = 0 then Real.exp (l / 2) else Real.exp (-(l / 2)) else (0 : ℝ)
    ∀ a : M, Matrix.det a = 1 → ∀ l : ℝ, 0 < l →
      (a 0 0 + a 1 1) = 2 * Real.cosh (l / 2) →
      ∃ x : M, Matrix.det x = 1 ∧ a * x = x * Matrix.of (Dg l) := by
  intro M Dg a hd l hl ht
  apply SpectralGeometry.Diag.diagonalize a hd (Real.exp (l / 2)) (Real.exp (-(l / 2)))
  · rw [Real.cosh_eq] at ht
    linarith
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · exact (Real.exp_lt_exp.mpr (by linarith : -(l / 2) < l / 2)).ne'
