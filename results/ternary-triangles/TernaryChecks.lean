import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lower bound for paths with a restriction on the last edge. -/

namespace TernaryPaths

open Finset

theorem clipped_bound {I : Type} [Fintype I] (H : I → I → ℝ)
    (hpos : ∀ i j, 0 ≤ H i j) (hsym : ∀ i j, H i j = H j i)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) (c : ℝ) (hc : 0 < c) :
    (∑ i, (c * ((∑ k, H i k) - z i) - c^2/4)) ≤
      ∑ i, ∑ j, H i j * max ((∑ k, H i k) - z j) 0 := by
  let d (i : I) := ∑ k, H i k
  let w (i : I) := c / max c (d i)
  have md (i : I) : 0 < max c (d i) := lt_of_lt_of_le hc (le_max_left _ _)
  have wp (i : I) : 0 ≤ w i := div_nonneg hc.le (md i).le
  have wu (i : I) : w i ≤ 1 := (div_le_one (md i)).mpr (le_max_left _ _)
  have anti {i j : I} (h : d i ≤ d j) : w j ≤ w i :=
    div_le_div_of_nonneg_left hc.le (md i) (max_le_max le_rfl h)
  have cap (i : I) : w i * d i ≤ c := by
    dsimp only [w]
    rw [div_mul_eq_mul_div, div_le_iff₀ (md i)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  have cost (i : I) :
      c * (d i - z i) - c^2/4 ≤ d i * (w i * (d i - z i)) := by
    have hz' := mul_le_mul_of_nonneg_right (cap i) (hz i)
    have base : c * d i - c^2/4 ≤ w i * d i * d i := by
      rcases le_total (d i) c with h|h
      · rw [show w i = 1 by simp [w, max_eq_left h, hc.ne']]
        nlinarith only [sq_nonneg (2*d i-c)]
      · have hd : 0 < d i := lt_of_lt_of_le hc h
        rw [show w i * d i = c by simp [w, max_eq_right h, hd.ne']]
        nlinarith only [sq_nonneg c]
    linarith only [base, hz']
  have pt (i j : I) :
      H i j * (w j * (d i-z j)) ≤ H i j * max (d i-z j) 0 := by
    apply mul_le_mul_of_nonneg_left _ (hpos i j)
    rcases le_total (d i-z j) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (wp j) h).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h (wu j)).trans (le_max_left _ _)
  have swap (i j : I) :
      H i j * (w i * (d i-z i)) + H j i * (w j * (d j-z j)) ≤
      H i j * (w j * (d i-z j)) + H j i * (w i * (d j-z i)) := by
    have s : 0 ≤ (d i-d j)*(w j-w i) := by
      rcases le_total (d i) (d j) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (anti h))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (anti h))
    rw [hsym j i]
    linarith only [mul_nonneg (hpos i j) s]
  let a (i j : I) := H i j * (w i * (d i-z i))
  let b (i j : I) := H i j * (w j * (d i-z j))
  have step : (∑ i, ∑ j, a i j) ≤ ∑ i, ∑ j, b i j := by
    have s : (∑ i, ∑ j, (a i j + a j i)) ≤
        ∑ i, ∑ j, (b i j + b j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => swap i j
    simp only [sum_add_distrib] at s
    rw [show (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j from sum_comm,
        show (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j from sum_comm] at s
    linarith only [s]
  refine le_trans ?_ (step.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j))
  apply sum_le_sum
  intro i _
  dsimp only [a]
  rw [← sum_mul]
  exact cost i

end TernaryPaths

/-! Three independent coordinate labels in a ternary section. -/

namespace TernaryStars

theorem mean_bound (a u v t : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    57*t*(a^2+(u+v)^2) + 9*t^3 + 108*a*u*v + 66*a*(u+v)*t ≤
      9*(a+u+v+t)^3 := by
  let b := u + v
  let s := a + b
  have hb : 0 ≤ b := add_nonneg hu hv
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have za : a = 0 := by linarith only [ha, hb, h]
    have zu : u = 0 := by dsimp [b] at h; linarith only [ha, hu, hv, h]
    have zv : v = 0 := by dsimp [b] at h; linarith only [ha, hu, hv, h]
    simp [za, zu, zv]
  · have hs : 0 < s := h
    have id :
        108*s*(9*(a+u+v+t)^3 -
          (57*t*(a^2+(u+v)^2) + 9*t^3 + 108*a*u*v + 66*a*(u+v)*t)) =
        (54*s*t - (30*s^2-48*a*b))^2 +
        (72*a^4 + 3168*a^3*b + 972*a^2*b^2 + 252*a*b^3 + 72*b^4) +
        2916*s*a*(u-v)^2 := by
      dsimp only [s, b]
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show 0 < 108*s by positivity)
    rw [id]
    positivity

end TernaryStars
