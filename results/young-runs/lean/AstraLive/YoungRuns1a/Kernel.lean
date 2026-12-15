import AstraLive.YoungRuns1a.KernelDefinition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace YoungRuns1a

private noncomputable def criticalDen (u : ℂ) : ℂ := 4 - 2 * u + u ^ 2

private theorem critical_components (u : ℂ) (hu : Complex.normSq u = 1) :
    Complex.normSq (criticalDen u) = 13 - 20 * u.re + 16 * u.re ^ 2 ∧
      (u ^ 2).re * (criticalDen u).re + (u ^ 2).im * (criticalDen u).im =
        8 * u.re ^ 2 - 2 * u.re - 3 := by
  let x := u.re
  let y := u.im
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two, x, y] using hu
  have hr : (u ^ 2).re = 2 * x ^ 2 - 1 := by
    simp only [pow_two, Complex.mul_re, x, y] at hunit ⊢
    linarith
  have hi : (u ^ 2).im = 2 * x * y := by
    simp only [pow_two, Complex.mul_im, x, y]
    ring
  have hdr : (criticalDen u).re = 3 - 2 * x + 2 * x ^ 2 := by
    simp [criticalDen, hr, x]
    ring
  have hdi : (criticalDen u).im = 2 * (x - 1) * y := by
    simp [criticalDen, hi, x, y]
    ring
  constructor
  · rw [Complex.normSq_apply, hdr, hdi]
    change _ = 13 - 20 * x + 16 * x ^ 2
    linear_combination (4 * (x - 1)^2) * hunit
  · rw [hr, hi, hdr, hdi]
    change _ = 8 * x ^ 2 - 2 * x - 3
    linear_combination (4 * x * (x - 1)) * hunit

private theorem criticalDen_norm_pos (x : ℝ) : 0 < 13 - 20 * x + 16 * x ^ 2 := by
  nlinarith [sq_nonneg (x - 5/8)]

/-- The critical `G` kernel has the scalar lower bound used for coercivity,
including at the unit-circle point where both sides vanish. -/
theorem critical_kernel_bound (u : ℂ) (hu : Complex.normSq u = 1) :
    (2 / 21 : ℝ) * (1 - u.re) ≤ 1 / 3 - (runKernel (u / 2)).re := by
  obtain ⟨hden, hnum⟩ := critical_components u hu
  have hpos : 0 < Complex.normSq (criticalDen u) := by
    rw [hden]
    exact criticalDen_norm_pos _
  have hnz := Complex.normSq_pos.mp hpos
  have hrescale : runKernel (u / 2) = u ^ 2 / criticalDen u := by
    unfold runKernel
    rw [show (1 - u / 2 + (u / 2)^2 : ℂ) = criticalDen u / 4 by unfold criticalDen; ring,
      show (u / 2)^2 = u^2 / 4 by ring]
    field_simp [hnz]
  rw [hrescale, Complex.div_re, ← add_div, hnum, hden]
  have hx : u.re ^ 2 ≤ 1 := by
    rw [Complex.normSq_apply] at hu
    nlinarith [sq_nonneg u.im]
  have hl : -1 ≤ u.re := by nlinarith [sq_nonneg (u.re + 1)]
  have hh : u.re ≤ 1 := by nlinarith [sq_nonneg (u.re - 1)]
  have hgap := mul_nonneg (sub_nonneg.mpr hh)
    (mul_nonneg (show 0 ≤ u.re + 1 by linarith) (show 0 ≤ 4 - u.re by linarith))
  -- Clear the positive norm-square denominator and use the factored difference.
  have hd := criticalDen_norm_pos u.re
  have he : (1 / 3 : ℝ) - (8 * u.re ^ 2 - 2 * u.re - 3) /
      (13 - 20 * u.re + 16 * u.re ^ 2) =
      ((1 / 3 : ℝ) * (13 - 20 * u.re + 16 * u.re ^ 2) -
        (8 * u.re ^ 2 - 2 * u.re - 3)) / (13 - 20 * u.re + 16 * u.re ^ 2) := by
    exact (congrArg (· - _) (mul_div_cancel_right₀ (1 / 3 : ℝ) hd.ne').symm).trans
      (sub_div _ _ _).symm
  rw [he, le_div_iff₀ hd]
  linear_combination (32 / 21 : ℝ) * hgap

/-- The scalar Fourier symbol bound for the three critical shift multipliers. -/
theorem critical_symbol_bound (x y z : ℂ)
    (hx : Complex.normSq x = 1) (hy : Complex.normSq y = 1) (hz : Complex.normSq z = 1) :
    (2 / 21 : ℝ) * ((1 - x.re) + (1 - y.re) + (1 - z.re)) ≤
      (1 - (runKernel (x / 2) + runKernel (y / 2) + runKernel (z / 2))).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
  linarith only [critical_kernel_bound x hx, critical_kernel_bound y hy,
    critical_kernel_bound z hz]

/-- The two scalar nonvanishing tests follow from the `G`-specific
corner enclosures and the energy and pairing bounds. -/
theorem corner_nonzero_of_bounds
    {origin pairing tail energy originCorrection pairingCorrection : ℝ}
    (horigin : 77 / 10 < origin) (hpairing : 91 / 10 < pairing)
    (htail : tail ^ 2 < 37 / 250) (htail₀ : 0 ≤ tail) (henergy₀ : 0 ≤ energy)
    (henergy : energy ^ 2 ≤ 21 * tail * energy)
    (hpoint : 2 * originCorrection ^ 2 ≤ energy ^ 2)
    (hpair : |pairingCorrection| ≤ tail * energy) :
    origin - originCorrection ≠ 0 ∧ pairing - pairingCorrection ≠ 0 := by
  have he : energy ≤ 21 * tail := by
    by_contra! h
    have hpos : 0 < energy := by linarith
    nlinarith [mul_pos (sub_pos.mpr h) hpos]
  have he₂ : energy ^ 2 ≤ (21 * tail) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 21 * tail + energy by linarith)]
  constructor
  · intro h
    rw [(sub_eq_zero.mp h).symm] at hpoint
    have hoge : (77 / 10 : ℝ)^2 ≤ origin^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr horigin.le) (show 0 ≤ origin + 77 / 10 by linarith)]
    nlinarith only [hoge, hpoint, he₂, htail]
  · intro h
    have hle := (le_abs_self pairingCorrection).trans hpair
    rw [← sub_eq_zero.mp h] at hle
    have hb := mul_le_mul_of_nonneg_left he htail₀
    nlinarith only [hle, hb, htail, hpairing]

end YoungRuns1a
