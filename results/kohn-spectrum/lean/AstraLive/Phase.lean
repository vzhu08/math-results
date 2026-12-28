import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp

namespace Kohn

private lemma phase_average {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (x y : ℕ) :
    (∑ i ∈ Finset.range k, (z^i)^x / (z^i)^y) =
      (if Nat.ModEq k x y then (1 : ℂ) else 0) * k := by
  have reduce (n : ℕ) : z^(n % k) = z^n := by
    rw [hz.eq_orderOf, pow_mod_orderOf]
  have eq : z^x = z^y ↔ Nat.ModEq k x y := by
    rw [← reduce x, ← reduce y]
    exact ⟨hz.pow_inj (Nat.mod_lt x hk) (Nat.mod_lt y hk), fun h => congrArg (z ^ ·) h⟩
  have hy := pow_ne_zero y (hz.ne_zero hk.ne')
  calc
    _ = ∑ i ∈ Finset.range k, (z^x / z^y)^i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, pow_right_comm z i x, pow_right_comm z i y]
    _ = _ := by
      by_cases h : Nat.ModEq k x y
      · simp [h, eq.mpr h, div_self hy]
      · have hr : z^x / z^y ≠ 1 := fun he => h (eq.mp ((div_eq_one_iff_eq hy).mp he))
        rw [geom_sum_eq hr, div_pow, pow_right_comm z x k, pow_right_comm z y k, hz.pow_eq_one]
        simp [h]

private lemma phase_sum {w : ℂ} (hw : w ≠ 0) (t a b : ℕ) (ha : 0 < a) :
    (∑ j ∈ Finset.range (a+b), w^(j+t*(a-1)) / w^(t*j+b)) =
      let v := w^t
      if w = v then ((a : ℂ) + (b : ℂ)) * w⁻¹ * w^a * (w⁻¹)^b
      else (w^a * (v⁻¹)^b - v^a * (w⁻¹)^b) / (w-v) := by
  let v := w^t
  have hv : v ≠ 0 := pow_ne_zero t hw
  have hp : v^(a-1) = v^a / v := by
    rw [eq_div_iff hv, ← pow_succ, Nat.sub_add_cancel ha]
  calc
    _ = (v^(a-1) / w^b) * ∑ j ∈ Finset.range (a+b), (w/v)^j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_add, pow_mul, pow_mul, div_pow]
      dsimp [v]
      ring
    _ = _ := by
      change _ = if w = v then ((a : ℂ) + (b : ℂ)) * w⁻¹ * w^a * (w⁻¹)^b
        else (w^a * (v⁻¹)^b - v^a * (w⁻¹)^b) / (w-v)
      rw [hp]
      by_cases h : w = v
      · rw [ite_eq_left h]
        simp only [← h, div_self hw, one_pow, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, Nat.cast_add, inv_pow]
        ring
      · have hr : w/v ≠ 1 := fun he => h ((div_eq_one_iff_eq hv).mp he)
        rw [geom_sum_eq hr, div_pow, pow_add, pow_add, div_sub_one hv]
        simp only [ite_eq_right h, inv_pow]
        field_simp

theorem lens_phase {k : ℕ} (hk : 0 < k) (z : ℂ) (hz : IsPrimitiveRoot z k)
    (t a b : ℕ) (ha : 0 < a) :
    (((Finset.range (a + b)).filter fun j =>
      Nat.ModEq k (j + t * (a - 1)) (t * j + b)).card : ℂ) =
    (∑ i ∈ Finset.range k,
      let w := z^i
      let v := w^t
      if w = v then ((a : ℂ) + (b : ℂ)) * w⁻¹ * w^a * (w⁻¹)^b
      else (w^a * (v⁻¹)^b - v^a * (w⁻¹)^b) / (w-v)) / (k : ℂ) := by
  rw [eq_div_iff (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne'), ← Finset.sum_boole, Finset.sum_mul]
  calc
    _ = ∑ j ∈ Finset.range (a+b), ∑ i ∈ Finset.range k,
          (z^i)^(j+t*(a-1)) / (z^i)^(t*j+b) :=
      Finset.sum_congr rfl fun j _ => (phase_average hk hz _ _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => phase_sum (pow_ne_zero i (hz.ne_zero hk.ne')) t a b ha

end Kohn
