import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpectralGeometry.Spin
open Real

private lemma mono_angle {a n : ℤ} {j : ℝ} (hn : 0 < (n : ℝ)) (hj : 0 ≤ j)
    (hl : j ≤ (a : ℝ)) (ha : 2 * a < n) :
    sin (j * (π / (n : ℝ))) ≤ sin (π * (a : ℝ) / n) := by
  have h : 2 * (a : ℝ) < n := by exact_mod_cast ha
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  · apply (div_le_iff₀ hn).mpr
    linarith [mul_lt_mul_of_pos_left h pi_pos]
  · rw [mul_comm π, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hl (by positivity)

private lemma inv_of_lower {x y d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (h : d * x ≤ y) : y⁻¹ ≤ d⁻¹ * x⁻¹ := by
  simpa only [mul_inv] using inv_anti₀ (mul_pos hd hx) h

private lemma low_angles {x : ℝ} (hx : 0 < x) (hs : 0 < sin x) (hu : x^2 ≤ 1 / 12) :
    8 / 3 * sin x ≤ sin (3*x) ∧ 19 / 6 * sin x ≤ sin (4*x) ∧ 10 / 3 * sin x ≤ sin (5*x) := by
  have hs' : sin x ^ 2 ≤ 1 / 12 :=
    (pow_le_pow_left₀ hs.le (Real.sin_le hx.le) 2).trans hu
  have hc : 19 / 20 ≤ cos x := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hd : 5 / 6 ≤ 1 - 2 * sin x ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sin_three_mul]
    linarith [mul_le_mul_of_nonneg_right hs' hs.le]
  · rw [show 4*x = 2*(2*x) by ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul_eq_one_sub]
    have h := mul_le_mul hc hd (by norm_num) (by linarith)
    linarith [mul_le_mul_of_nonneg_right h hs.le]
  · rw [show 5*x = 3*x + 2*x by ring, Real.sin_add, Real.sin_three_mul,
      Real.cos_two_mul_eq_one_sub, Real.cos_three_mul, Real.sin_two_mul]
    have he : (4 * cos x ^ 3 - 3 * cos x) * (2 * sin x * cos x) =
        8 * sin x * (cos x ^ 2)^2 - 6 * sin x * cos x ^ 2 := by ring
    rw [he, show cos x ^ 2 = 1 - sin x ^ 2 by linarith [Real.sin_sq_add_cos_sq x]]
    linarith [mul_le_mul_of_nonneg_right hs' hs.le, pow_pos hs 5]

theorem peak_bound {n a b c : ℤ} (ha : 3 ≤ a) (hb : a < b) (hc : b < c) (hn : 2*c < n) :
    (Real.sin (Real.pi*(a:ℝ)/n))⁻¹ + (Real.sin (Real.pi*(b:ℝ)/n))⁻¹ +
      (Real.sin (Real.pi*(c:ℝ)/n))⁻¹ < (Real.sin (Real.pi/(n:ℝ)))⁻¹ := by
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  let x := π / (n : ℝ)
  have hx : 0 < x := div_pos pi_pos hn₀
  have hx' : x < 2 / 7 := (div_lt_iff₀ hn₀).mpr (by linarith [Real.pi_lt_d4])
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have hu : x^2 ≤ 1 / 12 := (pow_le_pow_left₀ hx.le hx'.le 2).trans (by norm_num)
  obtain ⟨h₃,h₄,h₅⟩ := low_angles hx hs hu
  have he₃ := h₃.trans (mono_angle (a := a) hn₀ (by norm_num) (by exact_mod_cast ha) (by omega))
  have he₄ := h₄.trans (mono_angle (a := b) hn₀ (by norm_num)
    (by exact_mod_cast (show 4 ≤ b by omega)) (by omega))
  have he₅ := h₅.trans (mono_angle (a := c) hn₀ (by norm_num)
    (by exact_mod_cast (show 5 ≤ c by omega)) hn)
  refine lt_of_le_of_lt (add_le_add (add_le_add (inv_of_lower hs (by norm_num) he₃)
    (inv_of_lower hs (by norm_num) he₄)) (inv_of_lower hs (by norm_num) he₅)) ?_
  change _ < (sin x)⁻¹
  rw [← add_mul, ← add_mul]
  exact mul_lt_of_lt_one_left (inv_pos.mpr hs) (by norm_num)

theorem second_bound {n a : ℤ} (ha : 3 ≤ a) (hn : 2*a < n) :
    2 * (Real.sin (Real.pi*(a:ℝ)/n))⁻¹ < (Real.sin (Real.pi/(n:ℝ)))⁻¹ := by
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast (show 7 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := by linarith
  let x := π / (n : ℝ)
  have hx : 0 < x := div_pos pi_pos hn₀
  have hx' : x < 1 / 2 := (div_lt_iff₀ hn₀).mpr (by linarith [Real.pi_lt_d2])
  have hs : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_gt_three])
  have hu : sin x < 1 / 2 := (Real.sin_le hx.le).trans_lt hx'
  have h₃ : 2 * sin x < sin (3*x) := by
    have hsq : sin x ^ 2 < 1 / 4 := by nlinarith
    rw [Real.sin_three_mul]
    linarith [mul_lt_mul_of_pos_right hsq hs]
  have h := h₃.trans_le (mono_angle (a := a) hn₀ (by norm_num) (by exact_mod_cast ha) hn)
  have hpos : 0 < 2 * sin x := by positivity
  have hi := (inv_lt_inv₀ (hpos.trans h) hpos).mpr h
  rw [mul_inv] at hi
  change _ < (sin x)⁻¹
  linarith

end SpectralGeometry.Spin
