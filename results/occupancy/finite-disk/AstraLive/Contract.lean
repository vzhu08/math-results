import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace Vacancy

/-- Removing hit outcomes contracts a row even after previous restrictions.
Cross-multiplying the centered sums avoids dividing by the center or the
weighted partition function. -/
theorem remove_hit {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) (x : Ω → ℂ)
    (H : Finset Ω) (b : ℂ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a ≤ 1)
    (hx : ∀ a, ‖x a - b‖ ≤ (1 / 16 : ℝ) * ‖b‖) :
    ‖∑ a, (if a ∈ H then (0 : ℂ) else (p a : ℂ)) * x a‖ ≤
      (1 - (∑ a ∈ H, p a) / 2) * ‖∑ a, (p a : ℂ) * x a‖ := by
  let s := ∑ a, p a
  let u := ∑ a ∈ H, p a
  let z := ∑ a, (p a : ℂ) * x a
  let t := ∑ a ∈ H, (p a : ℂ) * x a
  have hs0 : 0 ≤ s := sum_nonneg fun a _ => hp a
  have hu : 0 ≤ u := sum_nonneg fun a _ => hp a
  have hus : u ≤ s :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => hp a)
  have masked : (∑ a, (if a ∈ H then (0 : ℂ) else (p a : ℂ)) * x a) = z - t := by
    have ht : t = ∑ a, if a ∈ H then (p a : ℂ) * x a else 0 := by
      rw [← sum_filter]
      simp [t]
    rw [ht]
    unfold z
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro a _
    by_cases h : a ∈ H <;> simp [h]
  rw [masked]
  change ‖z - t‖ ≤ (1 - u / 2) * ‖z‖
  rcases hs0.eq_or_lt with h | h
  · have he : ∀ a, p a = 0 := by
      intro a
      exact le_antisymm ((single_le_sum (fun j _ => hp j) (mem_univ a)).trans h.ge) (hp a)
    simp [z, t, he]
  have close (A : Finset Ω) :
      ‖(∑ a ∈ A, (p a : ℂ) * x a) - ((∑ a ∈ A, p a : ℝ) : ℂ) * b‖ ≤
        (∑ a ∈ A, p a) * ((1/16) * ‖b‖) := by
    rw [Complex.ofReal_sum, sum_mul, ← sum_sub_distrib, sum_mul]
    apply (norm_sum_le A _).trans
    refine sum_le_sum ?_
    intro a _
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (hp a)]
    exact mul_le_mul_of_nonneg_left (hx a) (hp a)
  have hz : ‖z - (s : ℂ) * b‖ ≤ s * ((1/16) * ‖b‖) := close univ
  have ht : ‖t - (u : ℂ) * b‖ ≤ u * ((1/16) * ‖b‖) := close H
  have lower : 15 * s * ‖b‖ ≤ 16 * ‖z‖ := by
    have hh := norm_sub_norm_le ((s : ℂ) * b) z
    rw [norm_mul, Complex.norm_of_nonneg hs0, norm_sub_rev] at hh
    linarith only [hh, hz]
  have error : ‖(s : ℂ)*t - (u : ℂ)*z‖ ≤ u / 2 * ‖z‖ := by
    rw [show (s : ℂ)*t - (u : ℂ)*z =
      s * (t - (u : ℂ)*b) - u * (z - (s : ℂ)*b) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs0, Complex.norm_of_nonneg hu]
    linarith only [mul_le_mul_of_nonneg_left ht hs0, mul_le_mul_of_nonneg_left hz hu,
      mul_le_mul_of_nonneg_left lower hu, mul_nonneg hu (norm_nonneg z)]
  apply le_of_mul_le_mul_left _ h
  rw [← Complex.norm_of_nonneg hs0, ← norm_mul,
    show (s : ℂ) * (z-t) = ((s-u : ℝ) : ℂ) * z - ((s : ℂ)*t - (u : ℂ)*z) by
      rw [Complex.ofReal_sub]
      ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hus), Complex.norm_of_nonneg hs0]
  have slack := mul_nonneg (mul_nonneg (sub_nonneg.mpr (show s ≤ 1 from hs)) hu) (norm_nonneg z)
  linarith only [slack, error]

end Vacancy
