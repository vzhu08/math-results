import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum

namespace Kohn

private theorem average_aux {ι : Type} [Fintype ι] (C A : ι → ℂ) {p M : ℕ} (hp : 0 < p)
    (ha : ∀ l, A l ^ (M*p) = 1)
    (h : ∀ i : ℕ, (∑ l, C l * (1 - (A l ^ M) ^ i)) = 0) :
    (∑ l, C l) = ∑ l, if A l ^ M = 1 then C l else 0 := by
  have hsum : (∑ i ∈ Finset.range p, ∑ l, C l * (1 - (A l ^ M) ^ i)) = 0 :=
    Finset.sum_eq_zero fun i _ => h i
  rw [Finset.sum_comm] at hsum
  apply sub_eq_zero.mp
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  apply (mul_eq_zero.mp _).resolve_right hp'
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases ht : A l ^ M = 1
  · simp [ht]
  · rw [ite_eq_right ht, sub_zero, ← Finset.mul_sum, Finset.sum_sub_distrib, geom_sum_eq ht,
      ← pow_mul, ha l]
    simp

theorem collapse {ι : Type} [Fintype ι] (C A B : ι → ℂ) {p M : ℕ} (hp : 0 < p)
    (ha : ∀ l, A l ^ (M*p) = 1) (hb : ∀ l, B l ^ (M*p) = 1)
    (he : ∀ l, A l ^ M = 1 ↔ B l ^ M = 1)
    (h : ∀ i j : ℕ, (∑ l, C l * (1 - (A l ^ M) ^ i) * (1 - (B l ^ M) ^ j)) = 0) :
    (∑ l, C l) = ∑ l, if A l ^ M = 1 then C l else 0 := by
  apply average_aux C A hp ha
  intro i
  rw [average_aux (fun l => C l * (1 - (A l ^ M) ^ i)) B hp hb (h i)]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : B l ^ M = 1
  · simp [hl, (he l).mpr hl]
  · simp [hl]

end Kohn
