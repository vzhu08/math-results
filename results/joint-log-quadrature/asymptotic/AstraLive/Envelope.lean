import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LogMoment

/-- If the minimum at k balances the value at b, both absolute extremes agree. -/
private lemma of_balance (a b t k : ℝ) (ha : 0 < a) (hak : a ≤ k) (hkb : k < b)
    (htk : t ≤ k) (hk : k = a ∨ k = t) (he : k^2/2 - t*k = -(b^2/2 - t*b)) :
    a ≤ k ∧ k < b ∧ 0 < b^2/2 - t*b ∧ k^2/2 - t*k = -(b^2/2 - t*b) ∧
      ∀ p : ℝ, a ≤ p → p ≤ b → |p^2/2 - t*p| ≤ b^2/2 - t*b := by
  have hd : 0 < (b-k) * (b+k-2*t) :=
    mul_pos (sub_pos.mpr hkb) (by linarith only [hkb, htk])
  have hf : 0 < b^2/2 - t*b := by linarith only [he, hd]
  refine ⟨hak, hkb, hf, he, ?_⟩
  intro p hp hpb
  apply abs_le.mpr
  constructor
  · rw [← he]
    rcases hk with hk | hk
    · have hprod : 0 ≤ (p-k) * (p+k-2*t) :=
        mul_nonneg (by linarith only [hp, hk]) (by linarith only [hp, hk, htk])
      linarith only [hprod]
    · rw [hk]
      linarith only [sq_nonneg (p-t)]
  · by_cases htp : t ≤ p
    · have hprod : 0 ≤ (b-p) * (b+p-2*t) :=
        mul_nonneg (sub_nonneg.mpr hpb) (by linarith only [hpb, htp])
      linarith only [hprod]
    · have hprod : 0 ≤ p * (2*t-p) :=
        mul_nonneg (ha.le.trans hp) (by linarith only [htp, ha, hp])
      linarith only [hprod, hf]

theorem envelope (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let t := if b ≤ (1 + Real.sqrt 2) * a then
        (a ^ 2 + b ^ 2) / (2 * (a + b))
      else b * (Real.sqrt 2 - 1)
    let k := if b ≤ (1 + Real.sqrt 2) * a then a else t
    let F := b ^ 2 / 2 - t * b
    a ≤ k ∧ k < b ∧ 0 < F ∧ k^2/2 - t*k = -F ∧
      ∀ p : ℝ, a ≤ p → p ≤ b → |p^2/2 - t*p| ≤ F := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hb := ha.trans hab
  by_cases h : b ≤ (1 + Real.sqrt 2) * a
  · -- The minimum is at the left endpoint.
    simp only [h, ↓reduceIte]
    refine of_balance _ _ _ _ ha le_rfl hab ?_ (Or.inl rfl) ?_
    · rw [div_le_iff₀ (by linarith only [ha, hb])]
      have hsq : (b-a)^2 ≤ (Real.sqrt 2 * a)^2 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hab.le) (by linarith only [h]) _
      rw [mul_pow, hs] at hsq
      linarith only [hsq]
    · have hd : 0 < a+b := add_pos ha hb
      field_simp
      ring
  · -- The minimum is at the vertex t.
    simp only [h, ↓reduceIte]
    refine of_balance _ _ _ _ ha ?_ ?_ le_rfl (Or.inr rfl) ?_
    · have hs1 : 1 < Real.sqrt 2 := by nlinarith only [hs, hs0]
      have hp := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sub_nonneg.mpr hs1.le)
      calc
        a = ((Real.sqrt 2)^2 - 1) * a := by rw [hs]; ring
        _ = (1 + Real.sqrt 2) * a * (Real.sqrt 2 - 1) := by ring
        _ ≤ _ := hp
    · have hs2 : Real.sqrt 2 < 2 := by nlinarith only [hs]
      linarith only [mul_pos hb (sub_pos.mpr hs2)]
    · have he : (Real.sqrt 2)^2 * b^2 = 2 * b^2 := by rw [hs]
      linarith only [he]

end LogMoment
