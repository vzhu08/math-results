import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OccupancyTilt

open Finset

set_option maxHeartbeats 1000000 in
theorem row_ratio {ι : Type*} [Fintype ι] (p : ι → ℝ) (w : ι → ℂ)
    (s : Finset ι) (u : ℝ) (z t : ℂ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hw : ∀ i, ‖w i - 1‖ ≤ 1/16)
    (hu : u = ∑ i ∈ s, p i)
    (hz : z = ∑ i, (p i : ℂ) * w i)
    (ht : t = ∑ i ∈ s, (p i : ℂ) * w i) :
    z ≠ 0 ∧ ‖(z-t)/z‖ ≤ 1-u/2 := by
  have close (a : Finset ι) :
      ‖(∑ i ∈ a, (p i : ℂ) * w i) - ((∑ i ∈ a, p i : ℝ) : ℂ)‖ ≤
      (∑ i ∈ a, p i) * (1/16) := by
    rw [Complex.ofReal_sum, ← sum_sub_distrib, sum_mul]
    apply (norm_sum_le a _).trans
    apply sum_le_sum
    intro i _
    rw [← mul_sub_one, norm_mul, Complex.norm_of_nonneg (hp i)]
    exact mul_le_mul_of_nonneg_left (hw i) (hp i)
  have cz := close univ
  rw [← hz, hs, Complex.ofReal_one, one_mul] at cz
  have ct := close s
  rw [← ht, ← hu] at ct
  have hu0 : 0 ≤ u := hu.symm ▸ sum_nonneg fun i _ => hp i
  have hu1 : u ≤ 1 := by
    rw [hu, ← hs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i)
  have nz : 15/16 ≤ ‖z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h
    linarith
  have zpos : 0 < ‖z‖ := by linarith
  have err : ‖t - ↑u*z‖ ≤ u/8 := by
    rw [show t - ↑u*z = (t-↑u)-↑u*(z-1) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_of_nonneg hu0]
    linarith only [ct, mul_le_mul_of_nonneg_left cz hu0]
  refine ⟨norm_pos_iff.mp zpos, ?_⟩
  rw [norm_div, div_le_iff₀ zpos, show z-t = (↑(1-u : ℝ) : ℂ)*z-(t-↑u*z) by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hu1)]
  linarith only [err, hu0, mul_le_mul_of_nonneg_left nz hu0]

end OccupancyTilt
