import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum

namespace Kohn

private theorem select_root {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (F A : ι → ℂ) (ha : ∀ i, A i ^ k = 1)
    (h : ∀ a : ℕ, (∑ i, F i * A i ^ a) = 0) {u : ℂ} (hu : u ^ k = 1) :
    (∑ i, if A i = u then F i else 0) = 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [zero_pow hk.ne'] at hu
  apply mul_right_cancel₀ (show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk.ne')
  rw [zero_mul]
  calc
    _ = ∑ i, F i * ∑ a ∈ Finset.range k, (A i / u) ^ a := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : A i = u
      · simp [hi, div_self hu0]
      · rw [ite_eq_right hi, geom_sum_eq (mt (div_eq_one_iff_eq hu0).mp hi), div_pow, ha i, hu]
        simp
    _ = ∑ a ∈ Finset.range k, (∑ i, F i * A i ^ a) / u ^ a := by
      simp_rw [Finset.mul_sum, div_pow, ← mul_div_assoc]
      rw [Finset.sum_comm]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = 0 := by simp [h]

theorem grid {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k) (C D A B : ι → ℂ)
    (ha : ∀ i, A i ^ k = 1) (hb : ∀ i, B i ^ k = 1)
    (h : ∀ a b : ℕ, (∑ i, (C i + ((a : ℂ) + (b : ℂ)) * D i) * A i ^ a * B i ^ b) = 0)
    {u v : ℂ} (hu : u ^ k = 1) (hv : v ^ k = 1) :
    (∑ i, if A i = u ∧ B i = v then C i else 0) = 0 ∧
    (∑ i, if A i = u ∧ B i = v then D i else 0) = 0 := by
  have hD (a b : ℕ) : (∑ i, D i * A i ^ a * B i ^ b) = 0 := by
    apply mul_left_cancel₀ (show (k : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hk.ne')
    rw [mul_zero]
    calc
      _ = (∑ i, (C i + (((a+k : ℕ) : ℂ) + (b : ℂ)) * D i) * A i ^ (a+k) * B i ^ b) -
          (∑ i, (C i + ((a : ℂ) + (b : ℂ)) * D i) * A i ^ a * B i ^ b) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, ha i, Nat.cast_add]
        ring
      _ = 0 := by rw [h, h, sub_self]
  have hC (a b : ℕ) : (∑ i, C i * A i ^ a * B i ^ b) = 0 := by
    have hab := h a b
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hab
    simpa [← mul_assoc, hD] using hab
  have project (F : ι → ℂ) (hf : ∀ a b : ℕ, (∑ i, F i * A i ^ a * B i ^ b) = 0) :
      (∑ i, if A i = u ∧ B i = v then F i else 0) = 0 := by
    have step (a : ℕ) : (∑ i, (if B i = v then F i else 0) * A i ^ a) = 0 := by
      simpa only [ite_mul, zero_mul] using
        select_root hk (fun i => F i * A i ^ a) B hb (hf a) hv
    simpa only [ite_and] using select_root hk (fun i => if B i = v then F i else 0) A ha step hu
  exact ⟨project C hC, project D hD⟩

end Kohn
