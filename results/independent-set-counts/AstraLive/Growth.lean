import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rational certificate for the growth of the sum of inverse powers.
The tangent bound follows from the integer Bernoulli inequality applied
to the tenth root and its reciprocal. -/

noncomputable section

namespace Spine.Lower

def H (x : ℝ) := x ^ ((-13 : ℝ)/10)

private theorem H_pos {x : ℝ} (hx : 0 < x) : 0 < H x :=
  Real.rpow_pos_of_pos hx _

private theorem H_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    H (x * y) = H x * H y := by
  unfold H
  rw [Real.mul_rpow hx.le hy.le]

private theorem pow_lower (u : ℝ) (hu : 0 ≤ u) (n : ℕ) :
    1 + (n : ℝ) * (u - 1) ≤ u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_right ih hu
    nlinarith only [hm, mul_nonneg hn (sq_nonneg (u - 1))]

private theorem tangent {x : ℝ} (hx : 0 < x) :
    (23 - 13 * x) / 10 ≤ H x := by
  let u := x ^ ((1 : ℝ) / 10)
  let v := x ^ ((-1 : ℝ) / 10)
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hv : 0 < v := Real.rpow_pos_of_pos hx _
  have huv : u * v = 1 := by
    dsimp only [u, v]
    rw [← Real.rpow_add hx,
      show (1 : ℝ) / 10 + (-1 : ℝ) / 10 = 0 by norm_num,
      Real.rpow_zero]
  have hsum : 2 ≤ u + v := by
    refine le_of_mul_le_mul_right ?_ hu
    nlinarith only [huv, sq_nonneg (u - 1)]
  have hu10 : u ^ (10 : ℕ) = x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      show (1 : ℝ) / 10 * ((10 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hv13 : v ^ (13 : ℕ) = H x := by
    dsimp only [v, H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      show (-1 : ℝ) / 10 * ((13 : ℕ) : ℝ) = (-13 : ℝ) / 10 by norm_num]
  have h₁ := pow_lower u hu.le 10
  have h₂ := pow_lower v hv.le 13
  rw [hu10] at h₁
  rw [hv13] at h₂
  norm_num at h₁ h₂
  linarith only [h₁, h₂, hsum]

theorem H_pow {r : ℝ} (hr : 0 < r) : H r ^ (10 : ℕ) = (r ^ (13 : ℕ))⁻¹ := by
  unfold H
  rw [← Real.rpow_mul_natCast hr.le,
    show (-13 : ℝ) / 10 * ((10 : ℕ) : ℝ) = -((13 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hr.le, Real.rpow_natCast]

private theorem coeff_le {r q : ℝ} (hr : 0 < r)
    (h : q ^ (10 : ℕ) * r ^ (13 : ℕ) ≤ 1) : q ≤ H r := by
  have hunit : H r ^ (10 : ℕ) * r ^ (13 : ℕ) = 1 := by
    rw [H_pow hr, inv_mul_cancel₀ (by positivity)]
  by_contra hn
  have hp : H r ^ (10 : ℕ) < q ^ (10 : ℕ) :=
    pow_lt_pow_left₀ (lt_of_not_ge hn) (H_pos hr).le (by norm_num)
  have hm := mul_lt_mul_of_pos_right hp (pow_pos hr 13)
  rw [hunit] at hm
  exact (not_lt_of_ge h) hm

private def L (d x r q : ℝ) : ℝ :=
  (23 * d - 13 * (x / r)) / 10 * q

private theorem one_term (d x r q : ℝ)
    (hd : 0 < d) (hx : 0 < x) (hr : 0 < r) (hq : 0 ≤ q)
    (h : q ^ (10 : ℕ) * r ^ (13 : ℕ) ≤ 1) :
    L d x r q * H d ≤ d * H x := by
  have hy : 0 < x / d / r := div_pos (div_pos hx hd) hr
  have hc := mul_le_mul (tangent hy) (coeff_le hr h) hq (H_pos hy).le
  calc
    L d x r q * H d =
        d * (((23 - 13 * (x / d / r)) / 10 * q) * H d) := by
      unfold L
      field_simp
    _ ≤ d * ((H (x / d / r) * H r) * H d) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hc (H_pos hd).le) hd.le
    _ = d * H x := by
      rw [← H_mul hy hr, div_mul_cancel₀ _ hr.ne',
        ← H_mul (div_pos hx hd) hd, div_mul_cancel₀ _ hd.ne']

theorem spread (t e : ℝ) (ht : 0 < t) (he : e ≤ t) (hl : t ≤ 2*e) :
    H (11*t+5*e) ≤ H (16*t+11*e) + H (32*t+11*e) + H (64*t+11*e) +
      H (128*t+11*e) + H (256*t+11*e) := by
  have hepos : 0 < e := by linarith only [ht, hl]
  let d := 11*t + 5*e
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have h₀ := one_term d (16*t+11*e) (70/43) (5306/10000)
    hd (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := one_term d (32*t+11*e) (118/43) (2691/10000)
    hd (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := one_term d (64*t+11*e) (214/43) (1241/10000)
    hd (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := one_term d (128*t+11*e) (406/43) (540/10000)
    hd (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := one_term d (256*t+11*e) (790/43) (227/10000)
    hd (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have hlin : d ≤
      L d (16*t+11*e) (70/43) (5306/10000) +
      L d (32*t+11*e) (118/43) (2691/10000) +
      L d (64*t+11*e) (214/43) (1241/10000) +
      L d (128*t+11*e) (406/43) (540/10000) +
      L d (256*t+11*e) (790/43) (227/10000) := by
    calc
      d ≤ d + (1907208083463 * (t - e) + 269485908037 * (2*e - t)) /
          101241581000000 := by
        apply le_add_of_nonneg_right
        exact div_nonneg
          (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr he))
            (mul_nonneg (by norm_num) (sub_nonneg.mpr hl)))
          (by norm_num)
      _ = _ := by
        dsimp only [L, d]
        ring
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃) h₄
  simp only [← add_mul, ← mul_add] at hsum
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hlin (H_pos hd).le).trans hsum) hd

end Spine.Lower

end
