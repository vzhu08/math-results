import Mathlib.Tactic.LinearCombination
import AstraLive.Model

namespace MixedPlane

variable {α : Type*}

private theorem sum_mod_cases {p m n : ℕ} (hm : m < p) (hn : n < p) :
    (m + n) % p = m + n ∨ (m + n) % p + p = m + n := by
  by_cases h : m + n < p
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    have h₁ : p ≤ m + n := by omega
    have h₂ : m + n - p < p := by omega
    rw [Nat.mod_eq_sub_mod h₁, Nat.mod_eq_of_lt h₂]
    exact Nat.sub_add_cancel h₁

-- Both integer sums are even and lie strictly below twice the modulus.
private theorem lift_sum {p : ℕ} [NeZero p] (hodd : Odd p)
    {u u' v v' : ZMod p} (hs : u + u' = v + v')
    (hu : u.val % 2 = u'.val % 2)
    (hv : v.val % 2 = v'.val % 2) :
    (u.val : ℤ) + (u'.val : ℤ) = (v.val : ℤ) + (v'.val : ℤ) := by
  have hc : ((u.val + u'.val : ℕ) : ZMod p) =
      ((v.val + v'.val : ℕ) : ZMod p) := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hs
  have hr := congrArg ZMod.val hc
  simp only [ZMod.val_natCast] at hr
  have h₁ := sum_mod_cases (ZMod.val_lt u) (ZMod.val_lt u')
  have h₂ := sum_mod_cases (ZMod.val_lt v) (ZMod.val_lt v')
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem small_int_zero {p : ℕ} [NeZero p] {z : ℤ}
    (lo : -(p : ℤ) < z) (hi : z < (p : ℤ))
    (hz : (z : ZMod p) = 0) : z = 0 := by
  have hpos : z.toNat < p := by omega
  have hneg : (-z).toNat < p := by omega
  have hd : z = (z.toNat : ℤ) - ((-z).toNat : ℤ) := by omega
  rw [hd] at hz
  simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at hz
  have he := congrArg ZMod.val hz
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hpos,
    Nat.mod_eq_of_lt hneg] at he
  omega

-- Equal bins give a bound on each weighted difference after scaling by 100.
private theorem weighted_bin_bound {p k m n : ℕ}
    (hp : 0 < p) (hk : k ≤ 30)
    (h : 100 * m / p = 100 * n / p) :
    -(30 * (p : ℤ)) ≤ 100 * ((k : ℤ) * ((m : ℤ) - (n : ℤ))) ∧
    100 * ((k : ℤ) * ((m : ℤ) - (n : ℤ))) ≤ 30 * (p : ℤ) := by
  have hm := Nat.mod_add_div (100 * m) p
  have hn := Nat.mod_add_div (100 * n) p
  rw [h] at hm
  have hrm := Nat.mod_lt (100 * m) hp
  have hrn := Nat.mod_lt (100 * n) hp
  have hlo : -(p : ℤ) ≤ 100 * ((m : ℤ) - (n : ℤ)) := by omega
  have hhi : 100 * ((m : ℤ) - (n : ℤ)) ≤ (p : ℤ) := by omega
  have hk0 : 0 ≤ (k : ℤ) := by omega
  have hkp : (k : ℤ) * (p : ℤ) ≤ 30 * (p : ℤ) :=
    mul_le_mul_of_nonneg_right (show (k : ℤ) ≤ 30 by omega)
      (show 0 ≤ (p : ℤ) by omega)
  rw [mul_left_comm (100 : ℤ) (k : ℤ)]
  constructor
  · have hl := mul_le_mul_of_nonneg_left hlo hk0
    rw [mul_neg] at hl
    exact (neg_le_neg hkp).trans hl
  · exact (mul_le_mul_of_nonneg_left hhi hk0).trans hkp

private theorem lift_weighted {p a b : ℕ} [NeZero p]
    (hp : 0 < p) (ha : a ≤ 30) (hb : b ≤ 30)
    {u u' v v' : ZMod p}
    (hd : (b : ZMod p) * (u - u') + (a : ZMod p) * (v - v') = 0)
    (hu : 100 * u.val / p = 100 * u'.val / p)
    (hv : 100 * v.val / p = 100 * v'.val / p) :
    (b : ℤ) * ((u.val : ℤ) - (u'.val : ℤ)) =
      -(a : ℤ) * ((v.val : ℤ) - (v'.val : ℤ)) := by
  obtain ⟨hu₁, hu₂⟩ := weighted_bin_bound hp hb hu
  obtain ⟨hv₁, hv₂⟩ := weighted_bin_bound hp ha hv
  have hz : (b : ℤ) * ((u.val : ℤ) - (u'.val : ℤ)) +
      (a : ℤ) * ((v.val : ℤ) - (v'.val : ℤ)) = 0 := by
    apply small_int_zero (p := p)
    · omega
    · omega
    · simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub,
        Int.cast_natCast, ZMod.natCast_zmod_val] using hd
  rw [neg_mul]
  omega

private theorem labelled_unique {p a b : ℕ} [NeZero p] {C : ℤ → α}
    (hp : 0 < p) (hodd : Odd p) (ha : a ≤ 30) (hb : b ≤ 30)
    (hC : SymmetricObstruction p a b C)
    {u u' v v' : ZMod p}
    (hs : u + u' = v + v')
    (hd : (b : ZMod p) * (u - u') + (a : ZMod p) * (v - v') = 0)
    (hu : label C u = label C u')
    (hv : label C v = label C v') : u = u' := by
  simp only [label, Prod.mk.injEq] at hu hv
  have hr (t : ZMod p) : 0 ≤ (t.val : ℤ) ∧ (t.val : ℤ) < (p : ℤ) := by
    have ht := ZMod.val_lt t
    omega
  have he : (u.val : ℤ) = (u'.val : ℤ) :=
    hC _ _ _ _ (hr u) (hr u') (hr v) (hr v')
      (lift_sum hodd hs hu.2.1 hv.2.1)
      (lift_weighted hp ha hb hd hu.2.2 hv.2.2)
      hu.1 hv.1
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    congrArg (fun n : ℤ => (n : ZMod p)) he

theorem mixed_plane_unique {p a b : ℕ} [Fact (Nat.Prime p)]
    (hp : 30 < p) (hodd : Odd p)
    (ha : 1 ≤ a ∧ a ≤ 30) (hb : 1 ≤ b ∧ b ≤ 30) (_hab : a ≠ b)
    (C : ℤ → α) (hC : SymmetricObstruction p a b C)
    (x y x' y' : ZMod p)
    (hsum : x + y = x' + y')
    (hquad : (a : ZMod p) * x ^ 2 + (b : ZMod p) * y ^ 2 =
      (a : ZMod p) * x' ^ 2 + (b : ZMod p) * y' ^ 2)
    (hxlab : label C ((a : ZMod p) * x) = label C ((a : ZMod p) * x'))
    (hylab : label C ((b : ZMod p) * y) = label C ((b : ZMod p) * y')) :
    x = x' ∧ y = y' := by
  suffices he : x = x' by
    rw [he] at hsum
    exact ⟨he, add_left_cancel hsum⟩
  by_cases hx : x = x'
  · exact hx
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro hz
    have hap : a < p := by omega
    have hval := congrArg ZMod.val hz
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hap, ZMod.val_zero] at hval
    omega
  apply mul_left_cancel₀ ha0
  refine labelled_unique (show 0 < p by omega) hodd ha.2 hb.2 hC ?_ ?_ hxlab hylab
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination hquad - ((b : ZMod p) * (y + y')) * hsum
  · linear_combination ((a : ZMod p) * (b : ZMod p)) * hsum

end MixedPlane
