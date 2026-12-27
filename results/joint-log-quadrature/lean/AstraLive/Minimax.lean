import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LogMoment

theorem minimax (ρ s U V : ℝ) (hr : 0 ≤ ρ) (hsmall : ρ ≤ 1 / 16)
    (hs : 0 ≤ s) (hsr : s ≤ ρ ^ 2)
    (hU : |U - (1 + s)| ≤ 16/15 * ρ * s)
    (hV : |V - (1 + 3*s)| ≤ 9/2 * ρ * s) :
    let d := 1 - 4 * s / 3
    let F := fun y : ℝ => max |y * U - 1| |y ^ 2 * V - 1|
    0 ≤ s ∧ s ≤ ρ ^ 2 ∧ 0 < d ∧
    |d * U - 1 + s / 3| ≤ 2 * ρ * s ∧
    |d ^ 2 * V - 1 - s / 3| ≤ 5 * ρ * s ∧
    F d ≤ (1 / 3 + 5 * ρ) * s ∧
    (∀ y : ℝ, 0 ≤ y → (1 / 3 - 5 * ρ) * s ≤ F y) := by
  intro d F
  have hρs : 0 ≤ ρ*s := mul_nonneg hr hs
  have hrs := mul_le_mul_of_nonneg_right hsmall hs
  have hs' : 16*s ≤ ρ := by
    linarith only [hsr, mul_le_mul_of_nonneg_right hsmall hr]
  have hd : 0 < d := by
    dsimp [d]
    linarith only [hs',hsmall]
  have hd1 : d ≤ 1 := by
    dsimp [d]
    linarith only [hs]
  have hd2 : d^2 ≤ 1 := by
    linarith only [mul_self_le_mul_self hd.le hd1]
  have hs2 : 16*s^2 ≤ ρ*s := by
    linarith only [mul_le_mul_of_nonneg_right hs' hs]
  have hs3 : s^3 ≤ s^2 := by
    have h : s ≤ 1 := by linarith only [hs',hsmall]
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg s)]
  have hu : 0 ≤ U := by linarith only [(abs_le.mp hU).1,hrs,hs]
  have hv : 0 ≤ V := by linarith only [(abs_le.mp hV).1,hrs,hs]

  have hdu : |d * U - 1 + s / 3| ≤ 2 * ρ * s := by
    have he : |d * (U - (1 + s))| ≤ 16/15 * ρ * s := by
      rw [abs_mul, abs_of_nonneg hd.le]
      exact (mul_le_mul hd1 hU (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have hid : d * U - 1 + s / 3 = d * (U - (1 + s)) - 4 * s^2 / 3 := by
      dsimp [d]
      ring
    rw [hid, abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hs2,sq_nonneg s,hρs]

  have hdv : |d ^ 2 * V - 1 - s / 3| ≤ 5 * ρ * s := by
    have he : |d^2 * (V - (1 + 3*s))| ≤ 9/2 * ρ * s := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
      exact (mul_le_mul hd2 hV (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have hid : d^2 * V - 1 - s / 3 =
        d^2 * (V - (1 + 3*s)) - 56 * s^2 / 9 + 16 * s^3 / 3 := by
      dsimp [d]
      ring
    have h3 : 0 ≤ s^3 := pow_nonneg hs _
    rw [hid, abs_le]
    constructor <;>
      linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hs2,hs3,h3,sq_nonneg s,hρs]

  refine ⟨hs,hsr,hd,hdu,hdv,?_,?_⟩
  · apply max_le
    · rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hdu).1,(abs_le.mp hdu).2,hs,hρs]
    · rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hdv).1,(abs_le.mp hdv).2,hs]
  · intro y _
    rcases le_total y d with h | h
    · apply le_trans _ (le_max_left _ _)
      linarith only [(abs_le.mp hdu).2,mul_le_mul_of_nonneg_right h hu,
        neg_le_abs (y*U-1),hρs]
    · have h' : d^2 ≤ y^2 := by
        rw [sq,sq]
        exact mul_self_le_mul_self hd.le h
      apply le_trans _ (le_max_right _ _)
      linarith only [(abs_le.mp hdv).1,mul_le_mul_of_nonneg_right h' hv,
        le_abs_self (y^2*V-1)]

end LogMoment
