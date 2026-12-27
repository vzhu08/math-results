import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

open MvPolynomial Finset

namespace Amrr

variable {r : ℕ}

theorem swap_poly (p : Polynomial ℚ) (i j t : Fin r) :
    rename (Equiv.swap i j) (p.eval₂ C (X t)) = p.eval₂ C (X (Equiv.swap i j t)) := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, map_sum, map_mul, rename_C, map_pow, rename_X]

theorem later_left (j t i : Fin r) (hij : i < j) (hjt : j < t)
    (a u : Fin r → MvPolynomial (Fin r) ℚ) (d : ℕ)
    (ha : ∀ l, rename (Equiv.swap i j) (a l) = a (Equiv.swap i j l))
    (hu : ∀ l, rename (Equiv.swap i j) (u l) = u (Equiv.swap i j l)) :
    let b := (X t : MvPolynomial (Fin r) ℚ) ^ d
    let Q := (1 - b * u t) * (∏ l ∈ Iio t, (a t - b * u l * a l))
    rename (Equiv.swap i j) Q = Q := by
  intro b Q
  have ht : Equiv.swap i j t = t :=
    Equiv.swap_apply_of_ne_of_ne (hij.trans hjt).ne' hjt.ne'
  have hb : rename (Equiv.swap i j) b = b := by rw [show b = _ ^ d from rfl, map_pow, rename_X, ht]
  simp only [Q, map_mul, map_sub, hb, hu, ha, ht, map_one, map_prod]
  congr 1
  refine prod_equiv (Equiv.swap i j) ?_ (fun _ _ => rfl)
  intro l
  rw [mem_Iio, mem_Iio, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem expand_right (j : Fin r) (a b : MvPolynomial (Fin r) ℚ) (c : ℚ) :
    ∃ (E : ℕ → MvPolynomial (Fin r) ℚ) (z : MvPolynomial (Fin r) ℚ),
      E 0 = 1 ∧ (∀ i : Fin r, i < j → ∀ k, rename (Equiv.swap i j) (E k) = E k) ∧
      (a - C c * b) ^ j.val =
        (∑ k ∈ range (j.val + 1), E k * a ^ (j.val - k) * b ^ k) + z * b ^ (j.val + 1) := by
  refine ⟨fun k => (-C c : MvPolynomial (Fin r) ℚ) ^ k * ↑(j.val.choose k), 0, by simp, ?_, ?_⟩
  · intro i _ k
    simp only [map_mul, map_pow, map_neg, rename_C, map_natCast]
  rw [zero_mul, add_zero, sub_eq_neg_add, ← neg_mul, add_pow]
  apply sum_congr rfl
  intro k _
  rw [mul_pow]
  dsimp only
  ring

theorem replace_from_left (A : MvPolynomial (Fin r) ℚ) (e : Fin r →₀ ℕ)
    (F G : Fin r → MvPolynomial (Fin r) ℚ)
    (step : ∀ j : Fin r,
      (A * (∏ i ∈ Ioi j, F i) * (∏ i ∈ Iio j, G i) * F j).coeff e =
      (A * (∏ i ∈ Ioi j, F i) * (∏ i ∈ Iio j, G i) * G j).coeff e) :
    (A * ∏ i, F i).coeff e = (A * ∏ i, G i).coeff e := by
  let stage (k : ℕ) := (A * ∏ i : Fin r, if i.val < k then G i else F i).coeff e
  have go (k : ℕ) (hk : k ≤ r) : stage 0 = stage k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      let j : Fin r := ⟨k, hk⟩
      have h₁ : univ.filter (fun i : Fin r => i.val < k) = Iio j := by ext; simp [j, Fin.lt_def]
      have h₂ : univ.filter (fun i : Fin r => ¬i.val < k) = Ici j := by ext; simp [j, Fin.le_def]
      have h₃ : univ.filter (fun i : Fin r => i.val < k+1) = Iic j := by ext; simp [j, Fin.le_def]
      have h₄ : univ.filter (fun i : Fin r => ¬i.val < k+1) = Ioi j := by ext; simp [j, Fin.lt_def]
      dsimp only [stage]
      rw [prod_ite, prod_ite, h₁, h₂, h₃, h₄,
        ← prod_Ioi_mul_eq_prod_Ici, ← prod_Iio_mul_eq_prod_Iic]
      convert step j using 2 <;> ac_rfl
  have h := go r le_rfl
  simpa only [stage, Nat.not_lt_zero, ite_false, Fin.isLt, ite_true] using h

end Amrr
