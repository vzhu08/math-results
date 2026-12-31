import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

theorem Leja.positive_third_bit_bound (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hmax : a ≤ 2 / 3)
    (hcap : b * (157 / 50 - a) ≤ 1) :
    a < 36 / 100 ∧
      4 * a * (b - a) / (1 + a ^ 2) + (a + b) ^ 2 / 24 ≤ 243 / 2000 := by
  let d : ℝ := 157 / 50 - a
  have hd : 0 < d := by dsimp [d]; linarith only [hmax]
  change b * d ≤ 1 at hcap
  have hsmall : a < 36 / 100 := by
    by_contra! hn
    have had := lt_of_lt_of_le (mul_lt_mul_of_pos_right hab hd) hcap
    have hpos : 0 ≤ d - 36 / 100 := by dsimp [d]; linarith only [hmax]
    have hh := mul_nonneg (sub_nonneg.mpr hn) hpos
    dsimp [d] at had hh
    nlinarith only [had, hh]
  refine ⟨hsmall, ?_⟩
  let u : ℝ := a - 9 / 50
  have hlo : -(9 / 50) ≤ u := by dsimp [u]; linarith only [ha]
  have hhi : u ≤ 9 / 50 := by dsimp [u]; linarith only [hsmall]
  have hlow : 0 ≤ 54289332224 / 1000000000000 - 7614309376 / 10000000000 * u + 400 * u ^ 2 := by
    nlinarith only [sq_nonneg (20 * u - 1 / 50), hlo]
  have hmid : 0 ≤ 74774212176 / 100000000 - 400 - 554433792 / 1000000 * u := by
    linarith only [hhi]
  have htail : 0 ≤ 952224 / 10000 + 52 / 10 * u - u ^ 2 := by
    have hint := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    nlinarith only [hint, hlo]
  have hpoly :
      0 ≤ 24 * (243 / 2000) * (1 + a ^ 2) * d ^ 2 -
        96 * a * (1 - a * d) * d - (1 + a * d) ^ 2 * (1 + a ^ 2) := by
    have hsum := add_nonneg hlow (add_nonneg (mul_nonneg hmid (sq_nonneg u))
      (mul_nonneg htail (sq_nonneg (u ^ 2))))
    dsimp [d]
    dsimp [u] at hsum
    linear_combination hsum
  have hw : 0 < 1 + a ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg a)
  have hl := mul_le_mul_of_nonneg_right hcap (mul_nonneg ha.le hd.le)
  have hbd : (a + b) * d ≤ 1 + a * d := by rw [add_mul]; linarith only [hcap]
  have hs := pow_le_pow_left₀ (mul_nonneg (add_nonneg ha.le (ha.trans hab).le) hd.le) hbd 2
  have hr := mul_le_mul_of_nonneg_right hs hw.le
  apply le_sub_iff_add_le.mp
  apply (div_le_iff₀ hw).mpr
  by_contra! h
  have bad := mul_lt_mul_of_pos_right h (sq_pos_of_pos hd)
  apply lt_irrefl (0 : ℝ)
  linear_combination 24 * bad + 96 * hl + hr + hpoly
