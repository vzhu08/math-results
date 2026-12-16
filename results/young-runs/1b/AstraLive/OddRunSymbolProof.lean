import AstraLive.OddRunSymbol
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace YoungRuns

private theorem criticalH_pos : 0 < criticalH := by
  unfold criticalH
  have h : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

private theorem criticalH_identity : 1 - criticalH ^ 2 = 2 * criticalH := by
  unfold criticalH
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem symbol_components (t : ℝ) (u : ℂ) :
    (oddDenominator ((t : ℂ) * u)).re = 1 + t * u.re - t ^ 2 * (u.re ^ 2 - u.im ^ 2) ∧
    (oddDenominator ((t : ℂ) * u)).im = t * u.im * (1 - 2 * t * u.re) := by
  constructor <;> simp [oddDenominator, Complex.mul_re, Complex.mul_im] <;> ring

private theorem critical_components {t : ℝ} (ht : 1 - t ^ 2 = 2 * t) (u : ℂ)
    (hu : Complex.normSq u = 1) :
    let z := (t : ℂ) * u
    let D := oddDenominator z
    Complex.normSq D = t ^ 2 * (9 + 4 * u.re - 4 * u.re ^ 2) ∧
      z.re * D.re + z.im * D.im = t ^ 2 * (2 * u.re + 1) := by
  dsimp
  obtain ⟨hre, him⟩ := symbol_components t u
  have hy : u.im ^ 2 = 1 - u.re ^ 2 := by
    rw [Complex.normSq_apply] at hu
    nlinarith
  constructor
  · rw [Complex.normSq_apply, hre, him, ← sq, ← sq, hy]
    calc
      _ = (1 - t ^ 2) ^ 2 + 5 * t ^ 2 + 2 * t * (1 - t ^ 2) * u.re -
          4 * t ^ 2 * u.re ^ 2 := by
        rw [mul_pow, mul_pow, hy]
        ring
      _ = _ := by rw [ht]; ring
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hre, him]
    calc
      _ = t * (1 - t ^ 2) * u.re + t ^ 2 := by
        calc
          _ = t * u.re + t ^ 2 * (u.re ^ 2 + u.im ^ 2) -
              t ^ 3 * u.re * (u.re ^ 2 + u.im ^ 2) := by ring
          _ = _ := by rw [hy]; ring
      _ = _ := by rw [ht]; ring

/-- The pointwise real-part estimate for H at the critical point, on the unit circle.
Summing over the three directions gives the symbol estimate in (2) of Part I. -/
theorem critical_odd_symbol_gap (u : ℂ) (hu : Complex.normSq u = 1) :
    (1 - u.re) / 6 ≤ 1 / 3 - (oddSymbol ((criticalH : ℂ) * u)).re := by
  have ht := criticalH_pos
  obtain ⟨hD, hN⟩ := critical_components criticalH_identity u hu
  have hx1 : u.re ≤ 1 := by
    rw [Complex.normSq_apply] at hu
    by_contra! h
    nlinarith [sq_nonneg u.im, sq_nonneg (u.re - 1)]
  have hx2 : -1 ≤ u.re := by
    rw [Complex.normSq_apply] at hu
    by_contra! h
    nlinarith [sq_nonneg u.im, sq_nonneg (u.re + 1)]
  have hp : 0 < 9 + 4 * u.re - 4 * u.re ^ 2 := by
    have hbound := mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ u.re + 1 by linarith only [hx2])
    nlinarith
  have hDp : 0 < Complex.normSq (oddDenominator ((criticalH : ℂ) * u)) := by
    rw [hD]
    exact mul_pos (pow_pos ht _) hp
  unfold oddSymbol
  rw [Complex.div_re, ← add_div, hN, le_sub_comm]
  apply (div_le_iff₀ hDp).mpr
  rw [hD]
  have hid :
      (1 / 3 - (1 - u.re) / 6) * (criticalH ^ 2 * (9 + 4 * u.re - 4 * u.re ^ 2)) -
        criticalH ^ 2 * (2 * u.re + 1) =
        criticalH ^ 2 * (1 - u.re) * ((2 * u.re + 1) ^ 2 + 2) / 6 := by ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

/-- The disk bound used to control the symbol at subcritical radii. -/
theorem re_div_one_add_le {w : ℂ} {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hw : ‖w‖ ≤ a) :
    (w / (1 + w)).re ≤ a / (1 + a) := by
  have hnorm : Complex.normSq w ≤ a ^ 2 := by
    rw [← Complex.sq_norm]
    gcongr
  have hre := (Complex.re_le_norm w).trans hw
  have hden : 0 < Complex.normSq (1 + w) := by
    apply Complex.normSq_pos.mpr
    intro hz
    have hz' : w = -1 := eq_neg_of_add_eq_zero_right hz
    simp [hz'] at hw
    exact (not_le_of_gt ha1) hw
  have h1a : 0 < 1 + a := by linarith
  rw [Complex.div_re, ← add_div]
  apply (div_le_div_iff₀ hden h1a).mpr
  have hh : 0 ≤ (1 - a) * (a - w.re) := mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hre)
  rw [Complex.normSq_apply] at hnorm ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  nlinarith only [hnorm, hh]

/-- Subcritical symbol estimate uniform over the closed disk of radius `t`. -/
theorem subcritical_odd_symbol_gap {t : ℝ} (ht0 : 0 ≤ t) (ht : t < criticalH)
    {z : ℂ} (hz : ‖z‖ ≤ t) : (oddSymbol z).re ≤ t / (1 + t - t ^ 2) := by
  have ht1 : t < 1 := by
    have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold criticalH at ht
    linarith
  have h2t : 2 * t < 1 - t ^ 2 := by
    have hs := mul_self_lt_mul_self ht0 ht
    nlinarith only [hs, ht, criticalH_identity]
  have htD : 0 < 1 - t ^ 2 := by linarith
  let a := t / (1 - t ^ 2)
  have ha : 0 ≤ a := div_nonneg ht0 htD.le
  have ha1 : a < 1 := (div_lt_iff₀ htD).mpr (by linarith)
  have hzD : 1 - t ^ 2 ≤ ‖1 - z * z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (z * z)
    rw [norm_one, norm_mul] at h
    have := mul_self_le_mul_self (norm_nonneg z) hz
    nlinarith
  have hzDpos := htD.trans_le hzD
  have hzDne : 1 - z * z ≠ 0 := norm_pos_iff.mp hzDpos
  let w := z / (1 - z * z)
  have hw : ‖w‖ ≤ a := by
    rw [show w = z / (1 - z * z) from rfl, norm_div]
    exact div_le_div₀ ht0 hz htD hzD
  have hsum : 1 + w ≠ 0 := by
    intro he
    have : w = -1 := eq_neg_of_add_eq_zero_right he
    simp [this] at hw
    exact (not_le_of_gt ha1) hw
  have hsym : oddSymbol z = w / (1 + w) := by
    have hclear : w * (1 - z * z) = z := div_mul_cancel₀ z hzDne
    have hD : oddDenominator z = (1 + w) * (1 - z * z) := by
      rw [add_mul, one_mul, hclear]
      unfold oddDenominator
      ring
    rw [oddSymbol, hD]
    calc
      _ = (w * (1 - z * z)) / ((1 + w) * (1 - z * z)) :=
        congrArg (· / ((1 + w) * (1 - z * z))) hclear.symm
      _ = _ := by
        field_simp [hsum, hzDne]
        exact mul_div_cancel_right₀ w (by simpa [pow_two] using hzDne)
  rw [hsym]
  convert re_div_one_add_le ha ha1 hw using 1
  dsimp [a]
  have hsum' : 1 + t - t ^ 2 ≠ 0 := by linarith
  field_simp [htD.ne', hsum']
  ring

end YoungRuns
