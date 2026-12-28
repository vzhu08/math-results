import Mathlib.Analysis.Complex.Basic

namespace Kohn

noncomputable def diffSeq {ι : Type} (d : ℕ) (w : ℂ) (A B : ι → ℕ → ℂ) (l : ι) (i : ℕ) :=
  A l i - if d ≤ i then w * B l (i-d) else 0

def Orth {ι : Type} [Fintype ι] (C : ι → ℂ) (A B : ι → ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), ∑ l, C l * A l i * B l (n-i)) = 0

theorem Orth.symm {ι : Type} [Fintype ι] {C : ι → ℂ} {A B : ι → ℕ → ℂ}
    (h : Orth C A B) : Orth C B A := by
  intro n
  rw [← h n, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n-i) = i by omega]
  exact Finset.sum_congr rfl fun l _ => mul_right_comm _ _ _

theorem Orth.sub {ι : Type} [Fintype ι] {C : ι → ℂ} {A B D : ι → ℕ → ℂ}
    (h : Orth C A D) (g : Orth C B D) (d : ℕ) (w : ℂ) : Orth C (diffSeq d w A B) D := by
  intro n
  simp only [diffSeq, mul_sub, sub_mul, Finset.sum_sub_distrib, h n, zero_sub, neg_eq_zero]
  have initial (k : ℕ) (hk : k ≤ d) :
      (∑ i ∈ Finset.range k, ∑ l,
        C l * (if d ≤ i then w * B l (i-d) else 0) * D l (n-i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp [show ¬ d ≤ i by omega]
  by_cases hd : d ≤ n
  · rw [show n+1 = d+(n-d+1) by omega, Finset.sum_range_add, initial d le_rfl, zero_add]
    refine Eq.trans ?_ (show w * (∑ i ∈ Finset.range (n-d+1), ∑ l,
      C l * B l i * D l (n-d-i)) = 0 by rw [g (n-d), mul_zero])
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ite_eq_left (show d ≤ d+i by omega), Nat.add_sub_cancel_left, Nat.sub_add_eq]
    ac_rfl
  · exact initial (n+1) (by omega)

theorem Orth.top {ι : Type} [Fintype ι] {C : ι → ℂ} {A B : ι → ℕ → ℂ}
    (h : Orth C A B) {a b : ℕ} (ha : ∀ l i, a < i → A l i = 0)
    (hb : ∀ l i, b < i → B l i = 0) : (∑ l, C l * A l a * B l b) = 0 := by
  have ht := h (a+b)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)),
    Nat.add_sub_cancel_left] at ht
  · exact ht
  · intro i _ hne
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hb l _ (by omega), mul_zero]
    · rw [ha l i hgt, mul_zero, zero_mul]

end Kohn
