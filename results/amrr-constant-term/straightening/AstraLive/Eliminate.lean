import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MvPolynomial Finset

namespace Amrr.Elimination

variable {r : ℕ} {i j : Fin r}

/-- An alternating polynomial has zero coefficient at a swap-fixed exponent. -/
private lemma swap_vanish {p : MvPolynomial (Fin r) ℚ} {m : Fin r →₀ ℕ}
    (hp : rename (Equiv.swap i j) p = -p) (hm : m i = m j) : p.coeff m = 0 := by
  have he : Finsupp.mapDomain (Equiv.swap i j) m = m := by
    ext t
    rw [Finsupp.mapDomain_equiv_apply]
    change m (Equiv.swap i j t) = m t
    rcases eq_or_ne t i with rfl | hi
    · rw [Equiv.swap_apply_left]; exact hm.symm
    rcases eq_or_ne t j with rfl | hj
    · rw [Equiv.swap_apply_right]; exact hm
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := coeff_rename_mapDomain _ (Equiv.swap i j).injective p m
  rw [he,hp,coeff_neg] at h
  linarith only [h]

/-- The two exchanged powers agree, and all other earlier factors are fixed. -/
private lemma paired {a : Fin r → MvPolynomial (Fin r) ℚ}
    (ha : ∀ t, rename (Equiv.swap i j) (a t) = a (Equiv.swap i j t))
    {B E : MvPolynomial (Fin r) ℚ} (hij : i < j)
    (hB : rename (Equiv.swap i j) B = -B) (hE : rename (Equiv.swap i j) E = E) :
    let P := ∏ t ∈ Iio j, a t ^ t.val
    rename (Equiv.swap i j) (B * P * (E * a j ^ i.val)) = -(B * P * (E * a j ^ i.val)) := by
  let Q := ∏ t ∈ (Iio j).erase i, a t ^ t.val
  have hQ : rename (Equiv.swap i j) Q = Q := by
    unfold Q
    rw [map_prod]
    apply prod_congr rfl
    intro t ht
    obtain ⟨hti,htj⟩ := mem_erase.mp ht
    rw [map_pow,ha,Equiv.swap_apply_of_ne_of_ne hti (mem_Iio.mp htj).ne]
  intro P
  have hP : P = a i ^ i.val * Q :=
    (mul_prod_erase _ (fun t : Fin r => a t ^ t.val) (mem_Iio.mpr hij)).symm
  rw [hP]
  simp only [map_mul,map_pow,ha,hQ,hB,hE,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

private lemma shifted {d s k : ℕ} (hle : k ≤ j.val) (hne : k ≠ 0)
    {a : Fin r → MvPolynomial (Fin r) ℚ}
    (ha : ∀ i t, rename (Equiv.swap i j) (a t) = a (Equiv.swap i j t))
    {B E : MvPolynomial (Fin r) ℚ}
    (hB : ∀ i : Fin r, i < j → rename (Equiv.swap i j) B = -B)
    (hE : ∀ i : Fin r, i < j → rename (Equiv.swap i j) E = E) :
    let b := (X j : MvPolynomial (Fin r) ℚ) ^ d
    let e := Finsupp.equivFunOnFinite.symm (fun t : Fin r => s + d * t.val)
    let P := ∏ t ∈ Iio j, a t ^ t.val
    (B * P * (E * a j ^ (j.val-k) * b ^ k)).coeff e = 0 := by
  intro b e P
  let i : Fin r := ⟨j.val-k,by omega⟩
  have hij : i < j := by change j.val-k < j.val; omega
  have hp := paired (ha i) hij (hB i hij) (hE i hij)
  have hle' := Nat.mul_le_mul_left d hle
  have hmem : Finsupp.single j (d*k) ≤ e := by
    rw [Finsupp.single_le_iff]
    change d*k ≤ s + d*j.val
    omega
  have he : (e - Finsupp.single j (d*k)) i = (e - Finsupp.single j (d*k)) j := by
    rw [Finsupp.tsub_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,
      Finsupp.single_apply,ite_eq_right hij.ne.symm,Nat.sub_zero]
    change s+d*(j.val-k) = s+d*j.val-d*k
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [← mul_assoc,show b^k = (X j : MvPolynomial (Fin r) ℚ)^(d*k) from (pow_mul _ _ _).symm,
    X_pow_eq_monomial,coeff_mul_monomial',ite_eq_left hmem,mul_one]
  exact swap_vanish hp he

end Amrr.Elimination

open Amrr.Elimination in
theorem Amrr.eliminate {r : ℕ} (d s : ℕ) (hs : s < d) (j : Fin r)
    (a : Fin r → MvPolynomial (Fin r) ℚ)
    (ha : ∀ i t, rename (Equiv.swap i j) (a t) = a (Equiv.swap i j t))
    (B : MvPolynomial (Fin r) ℚ)
    (hB : ∀ i : Fin r, i < j → rename (Equiv.swap i j) B = -B)
    (E : ℕ → MvPolynomial (Fin r) ℚ) (z : MvPolynomial (Fin r) ℚ)
    (h0 : E 0 = 1) (hE : ∀ i : Fin r, i < j → ∀ k, rename (Equiv.swap i j) (E k) = E k) :
    let b := (X j : MvPolynomial (Fin r) ℚ) ^ d
    let e := Finsupp.equivFunOnFinite.symm (fun i : Fin r => s + d * i.val)
    let P := ∏ i ∈ Iio j, a i ^ i.val
    (B * P * ((∑ k ∈ range (j.val + 1), E k * a j ^ (j.val - k) * b ^ k) +
       z * b ^ (j.val + 1))).coeff e = (B * P * a j ^ j.val).coeff e := by
  intro b e P
  have hex : (B * P * (z * b ^ (j.val+1))).coeff e = 0 := by
    have hgt : ¬ Finsupp.single j (d*(j.val+1)) ≤ e := by
      rw [Finsupp.single_le_iff]
      change ¬ d*(j.val+1) ≤ s+d*j.val
      rw [Nat.mul_succ]
      omega
    have he : b^(j.val+1) = (X j : MvPolynomial (Fin r) ℚ)^(d*(j.val+1)) :=
      (pow_mul _ _ _).symm
    rw [← mul_assoc,he,X_pow_eq_monomial,coeff_mul_monomial',ite_eq_right hgt]
  rw [mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hex,add_zero,Finset.mul_sum,MvPolynomial.coeff_sum,
    sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ j.val))]
  · rw [h0,Nat.sub_zero,one_mul,pow_zero,mul_one]
  · intro k hk hk'
    exact shifted (s := s) (d := d) (Nat.le_of_lt_succ (mem_range.mp hk)) hk' ha hB
      (fun i hi => hE i hi k)
