import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Weiss

theorem band_weights (r a t : ℝ) (hr : 0 < r) (ha : 0 < a) (ht : 0 ≤ t) :
    (r ≤ a → a ≤ 2*r → 2/9 ≤ r*a/(r+a)^2) ∧
    r*a/(r^2+a^2+t) ≤ 1/2 ∧
    r*a/(r^2+a^2+t) ≤ a/r ∧
    r*a/(r^2+a^2+t) ≤ r/a := by
  have hd : 0 < r^2+a^2+t :=
    add_pos_of_pos_of_nonneg (add_pos (pow_pos hr 2) (pow_pos ha 2)) ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hra har
    have h : 0 ≤ 2*a-r := by linarith only [hra, ha]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9)
      (pow_pos (add_pos hr ha) 2)).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ (2*r-a)*(2*a-r) := mul_nonneg (sub_nonneg.mpr har) h
      _ = _ := by ring
  · apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ (a-r)^2+t := add_nonneg (sq_nonneg (a-r)) ht
      _ = _ := by ring
  · apply (div_le_div_iff₀ hd hr).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ a*(a^2+t) := mul_nonneg ha.le (add_nonneg (sq_nonneg a) ht)
      _ = _ := by ring
  · apply (div_le_div_iff₀ hd ha).mpr
    apply sub_nonneg.mp
    calc
      0 ≤ r*(r^2+t) := mul_nonneg hr.le (add_nonneg (sq_nonneg r) ht)
      _ = _ := by ring

end Weiss
