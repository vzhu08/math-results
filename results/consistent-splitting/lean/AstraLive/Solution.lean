import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace SplitRectangle

def avg (f : ℝ → ℝ) : ℝ := (∫ t in (-1 : ℝ)..1, f t) / 2

-- The physical mode is (F (x/L) G y, 0). Tests are its multiples and a*x+b*y.
def F (t : ℝ) : ℝ := 1 - t^2
def G (t : ℝ) : ℝ := 1 - t^4

def energy (L : ℝ) : ℝ :=
  avg (fun t => (deriv F t)^2) * avg (fun t => G t ^ 2) / L^2 +
  avg (fun t => F t ^ 2) * avg (fun t => (deriv G t)^2)

def flux : ℝ := avg F * avg G

def curlLoad (L a b : ℝ) : ℝ :=
  -a * avg F * avg (deriv (deriv G)) + b * avg (deriv F) * avg (deriv G) / L

theorem singular (L ν : ℝ) (hL : 0 < L) (hr : L^2 = 14 / 3) (hν : 0 < ν) :
    F (-1) = 0 ∧ F 1 = 0 ∧ G (-1) = 0 ∧ G 1 = 0 ∧ F 0 * G 0 ≠ 0 ∧
    0 < flux ∧
    ∃ p : ℝ, p ≠ 0 ∧
      (∀ t : ℝ, ν * energy L * t + p * flux * t = 0) ∧
      (∀ a b : ℝ, p * a + ν * curlLoad L a b = 0) := by
  have ftc (f g : ℝ → ℝ) (hg : Continuous g) (h : ∀ t, HasDerivAt f (g t) t) :
      avg g = (f 1 - f (-1)) / 2 := by
    unfold avg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1 : ℝ)) (b := 1) (fun x _ => h x) (hg.intervalIntegrable _ _)]
  have df : deriv F = fun t => -2*t := by
    funext t
    have h : HasDerivAt F (-2*t) t := by
      unfold F
      convert ((hasDerivAt_id' t).pow 2).const_sub (1 : ℝ) using 1 <;> norm_num <;> ring
    exact h.deriv
  have dg : deriv G = fun t => -4*t^3 := by
    funext t
    have h : HasDerivAt G (-4*t^3) t := by
      unfold G
      convert ((hasDerivAt_id' t).pow 4).const_sub (1 : ℝ) using 1 <;> norm_num <;> ring
    exact h.deriv
  have ddg : deriv (deriv G) = fun t => -12*t^2 := by
    funext t
    have h : HasDerivAt (deriv G) (-12*t^2) t := by
      rw [dg]
      convert ((hasDerivAt_id' t).pow 3).const_mul (-4 : ℝ) using 1 <;> norm_num <;> ring
    exact h.deriv
  have mf : avg F = 2/3 := by
    unfold F
    rw [ftc (fun t => t - t^3/3) (fun t => 1 - t^2) (by fun_prop) (by
      intro t
      convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 3) using 1 <;> norm_num <;> ring)]
    norm_num
  have mg : avg G = 4/5 := by
    unfold G
    rw [ftc (fun t => t - t^5/5) (fun t => 1 - t^4) (by fun_prop) (by
      intro t
      convert (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 5).div_const 5) using 1 <;> norm_num <;> ring)]
    norm_num
  have mf2 : avg (fun t => F t ^ 2) = 8/15 := by
    unfold F
    rw [ftc (fun t => t - 2*t^3/3 + t^5/5) (fun t => (1 - t^2)^2) (by fun_prop) (by
      intro t
      convert ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).pow 3).const_mul 2).div_const 3)).add (((hasDerivAt_id' t).pow 5).div_const 5) using 1 <;> norm_num <;> ring)]
    norm_num
  have mg2 : avg (fun t => G t ^ 2) = 32/45 := by
    unfold G
    rw [ftc (fun t => t - 2*t^5/5 + t^9/9) (fun t => (1 - t^4)^2) (by fun_prop) (by
      intro t
      convert ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).pow 5).const_mul 2).div_const 5)).add (((hasDerivAt_id' t).pow 9).div_const 9) using 1 <;> norm_num <;> ring)]
    norm_num
  have mdf2 : avg (fun t => (deriv F t)^2) = 4/3 := by
    rw [df]
    rw [ftc (fun t => 4*t^3/3) (fun t => (-2*t)^2) (by fun_prop) (by
      intro t
      convert (((hasDerivAt_id' t).pow 3).const_mul 4).div_const 3 using 1 <;> norm_num <;> ring)]
    norm_num
  have mdg2 : avg (fun t => (deriv G t)^2) = 16/7 := by
    rw [dg]
    rw [ftc (fun t => 16*t^7/7) (fun t => (-4*t^3)^2) (by fun_prop) (by
      intro t
      convert (((hasDerivAt_id' t).pow 7).const_mul 16).div_const 7 using 1 <;> norm_num <;> ring)]
    norm_num
  have mdf : avg (deriv F) = 0 := by
    rw [df]
    rw [ftc (fun t => -(t^2)) (fun t => -2*t) (by fun_prop) (by
      intro t
      convert ((hasDerivAt_id' t).pow 2).neg using 1 <;> norm_num <;> ring)]
    norm_num
  have mddg : avg (deriv (deriv G)) = -4 := by
    rw [ddg]
    rw [ftc (fun t => -4*t^3) (fun t => -12*t^2) (by fun_prop) (by
      intro t
      convert ((hasDerivAt_id' t).pow 3).const_mul (-4 : ℝ) using 1 <;> norm_num <;> ring)]
    norm_num
  have fl : flux = 8/15 := by unfold flux; rw [mf, mg]; norm_num
  have en : energy L = 64/45 := by
    unfold energy
    rw [mdf2, mg2, mf2, mdg2, hr]
    norm_num
  refine ⟨by norm_num [F], by norm_num [F], by norm_num [G], by norm_num [G],
    by norm_num [F, G], by rw [fl]; norm_num, -8*ν/3, by linarith, ?_, ?_⟩
  · intro t
    rw [fl, en]
    ring
  · intro a b
    unfold curlLoad
    rw [mf, mdf, mddg]
    ring

end SplitRectangle
