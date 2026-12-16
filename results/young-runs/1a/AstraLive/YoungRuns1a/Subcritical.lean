import AstraLive.YoungRuns1a.Kernel

namespace YoungRuns1a

private theorem re_le_of_normSq_le {z : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : Complex.normSq z ≤ a ^ 2) : z.re ≤ a := by
  rw [Complex.normSq_apply] at h
  by_contra! hlt
  nlinarith [sq_nonneg z.im, mul_pos (sub_pos.mpr hlt) (show 0 < z.re + a by linarith)]

private theorem unit_disk_real_part {w : ℂ} {a : ℝ} (ha : 0 ≤ a) (h₁ : a < 1)
    (hw : Complex.normSq w ≤ a ^ 2) : (w / (1 + w)).re ≤ a / (1 + a) := by
  have hpos : 0 < Complex.normSq (1 + w) := Complex.normSq_pos.mpr (by
    intro h
    have hn : w = -1 := by linear_combination h
    rw [hn, Complex.normSq_neg, Complex.normSq_one] at hw
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + a by linarith)])
  have hden : Complex.normSq (1 + w) = 1 + 2 * w.re + Complex.normSq w := by
    simp [Complex.normSq_apply]
    ring
  have hnum : w.re * (1 + w).re + w.im * (1 + w).im = w.re + Complex.normSq w := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.div_re, ← add_div, hnum, div_le_div_iff₀ hpos (by linarith), hden]
  have hre := re_le_of_normSq_le ha hw
  nlinarith only [hw, mul_nonneg (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr hre)]

/-- The real part of the compressed-run multiplier on the circle of radius
`t` is at most its value at the positive point. -/
theorem subcritical_kernel_bound (t : ℝ) (ht : 0 ≤ t) (hhalf : t < 1 / 2)
    (u : ℂ) (hu : Complex.normSq u = 1) :
    (runKernel ((t : ℂ) * u)).re ≤ t ^ 2 / (1 - t + t ^ 2) := by
  let z : ℂ := (t : ℂ) * u
  let f : ℂ := z ^ 2 / (1 - z)
  let a : ℝ := t ^ 2 / (1 - t)
  have h₁ : 0 < 1 - t := by linarith
  have ha : 0 ≤ a := div_nonneg (sq_nonneg _) h₁.le
  have ha₁ : a < 1 := by
    dsimp [a]
    rw [div_lt_iff₀ h₁]
    nlinarith [mul_nonneg ht (show 0 ≤ 1 / 2 - t by linarith)]
  have hz : Complex.normSq z = t ^ 2 := by
    rw [show z = (t : ℂ) * u from rfl, Complex.normSq_mul, hu, mul_one]
    simp [Complex.normSq_apply, pow_two]
  have hzre := re_le_of_normSq_le ht hz.le
  have hden : (1 - t)^2 ≤ Complex.normSq (1 - z) := by
    have hform : Complex.normSq (1 - z) = 1 - 2 * z.re + t^2 := by
      rw [← hz]
      simp [Complex.normSq_apply]
      ring
    rw [hform]
    nlinarith
  have hn : 1 - z ≠ 0 := Complex.normSq_pos.mp (lt_of_lt_of_le (sq_pos_of_pos h₁) hden)
  have hf : Complex.normSq f ≤ a ^ 2 := by
    dsimp [f, a]
    rw [map_div₀, map_pow, hz, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h₁) hden
  have hff : 1 + f ≠ 0 := by
    intro he
    have hbad : f = -1 := by linear_combination he
    rw [hbad, Complex.normSq_neg, Complex.normSq_one] at hf
    nlinarith [mul_pos (sub_pos.mpr ha₁) (show 0 < 1 + a by linarith)]
  have hd : 1 - z + z ^ 2 ≠ 0 := by
    intro he
    apply hff
    dsimp [f]
    field_simp [hn]
    linear_combination he
  have hrescale : runKernel z = f / (1 + f) := by
    dsimp [runKernel, f]
    field_simp [hn, hd]
  have hr : a / (1 + a) = t ^ 2 / (1 - t + t ^ 2) := by
    have hp : 0 < 1 - t + t^2 := add_pos_of_pos_of_nonneg h₁ (sq_nonneg _)
    dsimp [a]
    field_simp [h₁.ne', hp.ne']
  rw [show (t : ℂ) * u = z from rfl, hrescale, ← hr]
  exact unit_disk_real_part ha ha₁ hf

/-- The real-part estimate for the symbol strictly inside the critical disk. -/
theorem subcritical_symbol_bound (t : ℝ) (ht : 0 ≤ t) (hhalf : t < 1 / 2)
    (x y z : ℂ) (hx : Complex.normSq x = 1) (hy : Complex.normSq y = 1)
    (hz : Complex.normSq z = 1) :
    1 - 3 * (t ^ 2 / (1 - t + t ^ 2)) ≤
      (1 - (runKernel ((t : ℂ) * x) + runKernel ((t : ℂ) * y) +
        runKernel ((t : ℂ) * z))).re := by
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
  linarith only [subcritical_kernel_bound t ht hhalf x hx,
    subcritical_kernel_bound t ht hhalf y hy, subcritical_kernel_bound t ht hhalf z hz]

end YoungRuns1a
