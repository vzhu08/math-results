import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement

namespace Kohn

theorem on_progression {ι : Type} [Fintype ι] {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (A : ι → ℂ) (P : ι → Polynomial ℂ) (ha : ∀ i, A i ^ k = 1) (x : ℕ)
    (h : ∀ r : ℕ, (∑ i, (P i).eval ((x + M*r : ℕ) : ℂ) * A i ^ (x+M*r)) = 0)
    (t : ℂ) : (∑ i, (P i).eval t * A i ^ x) = 0 := by
  let p := ∑ i, P i * Polynomial.C (A i ^ x)
  have he (z : ℂ) : p.eval z = ∑ i, (P i).eval z * A i ^ x := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  let sample := fun r : ℕ => ((x + M*(k*r) : ℕ) : ℂ)
  have hinj : Function.Injective sample := by
    intro r s hrs
    have hrs' : x + M*(k*r) = x + M*(k*s) := Nat.cast_injective (R := ℂ) hrs
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hrs'))
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨r,rfl⟩
    change p.eval (sample r) = 0
    rw [he, ← h (k*r)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, pow_mul, pow_right_comm (A i) M k, ha, one_pow, one_pow, mul_one]
  rw [← he, hp, Polynomial.eval_zero]

private theorem project_root {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k)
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

theorem project_order {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (A : ι → ℂ) (P : ι → Polynomial ℂ) (ha : ∀ i, A i ^ k = 1)
    (h : ∀ n : ℕ, (∑ i, (P i).eval (n:ℂ) * A i ^ n) = 0) (N n : ℕ) :
    (∑ i, if orderOf (A i) = N then (P i).eval (n:ℂ) * A i ^ n else 0) = 0 := by
  let F := fun i => (P i).eval (n:ℂ) * A i ^ n
  have hf (a : ℕ) : ∑ i, F i * A i ^ a = 0 := by
    simp only [F, mul_assoc, ← pow_add]
    exact on_progression hk (M := 1) one_pos A P ha (n+a) (fun r => h _) n
  have hmem : ∀ i ∈ Finset.univ, A i ∈ Finset.univ.image A := fun i hi =>
    Finset.mem_image_of_mem A hi
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  refine Finset.sum_eq_zero fun u hu => ?_
  have huk : u ^ k = 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact ha i
  by_cases ho : orderOf u = N
  · have he := project_root hk F A ha hf huk
    rw [← Finset.sum_filter] at he
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (show orderOf (A i) = N by rw [(Finset.mem_filter.mp hi).2, ho])]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2, ite_eq_right ho]

end Kohn
