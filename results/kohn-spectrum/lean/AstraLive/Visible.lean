import AstraLive.Mass
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp

namespace Kohn

private lemma visible_weight {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x*y ≠ -1) :
    ∃ q : Bool, wt q x y + wt q y⁻¹ x⁻¹ ≠ 0 := by
  by_cases he : x = y
  · subst y
    refine ⟨true, ?_⟩
    simp only [wt, ↓reduceIte, inv_inv]
    intro hz
    apply h
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = (x⁻¹ + x) * x := by rw [add_mul, inv_mul_cancel₀ hx, add_comm]
      _ = 0 := by rw [hz, zero_mul]
  · refine ⟨false, ?_⟩
    have hi : y⁻¹ ≠ x⁻¹ := inv_injective.ne (Ne.symm he)
    have hf : y⁻¹ - x⁻¹ = (x-y)/(x*y) := by field_simp
    simp only [wt, he, hi, Bool.false_eq_true, ↓reduceIte, hf, inv_div]
    intro hz
    apply h
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = ((x-y)⁻¹ + x*y/(x-y)) * (x-y) := by
        rw [add_mul, inv_mul_cancel₀ (sub_ne_zero.mpr he), div_mul_cancel₀ _ (sub_ne_zero.mpr he),
          add_comm]
      _ = 0 := by rw [hz, zero_mul]

private lemma visible_one {k t u : ℕ} {z : ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k)
    (ht : z * z^t ≠ -1)
    (h : ∀ (q : Bool) (x y : ℂ), x^k = 1 → y^k = 1 →
      ((if x^t = y then (1:ℂ) else 0) + (if y^t = x ∧ x ≠ y then (1:ℂ) else 0)) *
        (wt q x y + wt q y⁻¹ x⁻¹) / (k : ℂ) =
      ((if x^u = y then (1:ℂ) else 0) + (if y^u = x ∧ x ≠ y then (1:ℂ) else 0)) *
        (wt q x y + wt q y⁻¹ x⁻¹) / (k : ℂ)) :
    z^t = z^u ∨ z^(t*u) = z := by
  have hz₀ := hz.ne_zero hk.ne'
  obtain ⟨q, hq⟩ := visible_weight hz₀ (pow_ne_zero t hz₀) ht
  have e := h q z (z^t) hz.pow_eq_one (by rw [pow_right_comm, hz.pow_eq_one, one_pow])
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have eq := mul_right_cancel₀ hq ((div_left_inj₀ hk₀).mp e)
  by_cases he : z^u = z^t
  · exact Or.inl he.symm
  right
  rw [pow_mul]
  by_contra hn
  simp only [he, hn, false_and, ↓reduceIte, add_zero] at eq
  split at eq <;> norm_num at eq

theorem visible {k t u : ℕ} {z : ℂ} (hk : 0 < k) (hz : IsPrimitiveRoot z k)
    (h : ∀ (q : Bool) (x y : ℂ), x^k = 1 → y^k = 1 →
      ((if x^t = y then (1:ℂ) else 0) + (if y^t = x ∧ x ≠ y then (1:ℂ) else 0)) *
        (wt q x y + wt q y⁻¹ x⁻¹) / (k : ℂ) =
      ((if x^u = y then (1:ℂ) else 0) + (if y^u = x ∧ x ≠ y then (1:ℂ) else 0)) *
        (wt q x y + wt q y⁻¹ x⁻¹) / (k : ℂ)) :
    Nat.ModEq k t u ∨ Nat.ModEq k (t*u) 1 := by
  have convert_pow {i j : ℕ} (he : z^i = z^j) : Nat.ModEq k i j := by
    apply hz.pow_inj (Nat.mod_lt i hk) (Nat.mod_lt j hk)
    rw [hz.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, he]
  suffices z^t = z^u ∨ z^(t*u) = z from
    this.imp convert_pow (fun he => convert_pow (j := 1) (by rw [pow_one, he]))
  by_cases ht : z * z^t = -1
  · by_cases hu : z * z^u = -1
    · exact Or.inl (mul_left_cancel₀ (hz.ne_zero hk.ne') (ht.trans hu.symm))
    · have hs := visible_one (t := u) (u := t) hk hz hu
        (fun q x y hx hy => (h q x y hx hy).symm)
      rw [mul_comm u t] at hs
      exact hs.imp_left Eq.symm
  · exact visible_one hk hz ht h

end Kohn
