import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

open MvPolynomial Finset

namespace Amrr
variable {n : ℕ}

private theorem repeated (K : MvPolynomial (Fin n) ℤ)
    (halt : ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) K = -K)
    (d : Fin n →₀ ℕ) (i j : Fin n) (hne : i ≠ j) (heq : d i = d j) :
    K.coeff d = 0 := by
  have h := coeff_rename_mapDomain _ (Equiv.swap i j).injective K d
  have hs : Finsupp.mapDomain (Equiv.swap i j) d = d := by
    ext a
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    by_cases hi : a = i
    · subst a
      rw [Equiv.swap_apply_left, heq]
    by_cases hj : a = j
    · subst a
      rw [Equiv.swap_apply_right, heq]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hs, halt i j hne, coeff_neg] at h
  omega

private theorem forced (v : Fin n → ℕ) (lo : ∀ i, i.val ≤ v i)
    (hi : ∀ i, v i < n) (inj : Function.Injective v) (i : Fin n) :
    v i = i.val := by
  suffices ∀ k, ∀ j : Fin n, n - j.val = k → v j = j.val from this _ i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj
    by_contra hne
    let t : Fin n := ⟨v j, hi j⟩
    have ht : t.val = v j := rfl
    have hgt := lo j
    have eq : v t = v j := (ih (n - t.val) (by omega) t rfl).trans ht
    exact hne (ht.symm.trans (congrArg Fin.val (inj eq)))

private theorem multiply (e c : Fin n → ℕ) :
    (∏ i, (X i : MvPolynomial (Fin n) ℤ) ^ e i * ↑(c i)) =
      monomial (Finsupp.equivFunOnFinite.symm e) (↑(∏ i, c i) : ℤ) := by
  have h : (∑ i, Finsupp.single i (e i)) = Finsupp.equivFunOnFinite.symm e := by
    ext a
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [prod_mul_distrib, ← prod_natCast]
  simp only [X_pow_eq_monomial, ← monomial_sum_one,
    h, ← C_eq_natCast, ← monomial_zero', monomial_mul_monomial, add_zero, one_mul]

theorem extract (K : MvPolynomial (Fin n) ℤ)
    (halt : ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) K = -K)
    (lead : K.coeff (Finsupp.equivFunOnFinite.symm Fin.val) = 1) :
    (K * ∏ i : Fin n, (1 + X i) ^ (n - 1 - i.val)).coeff
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val + (n - 1 - i.val))) = 1 := by
  let a (i : Fin n) := n - 1 - i.val
  let F (i : Fin n) (b : Fin (a i + 1)) : MvPolynomial (Fin n) ℤ :=
    (X i : MvPolynomial (Fin n) ℤ) ^ b.val * ↑((a i).choose b.val)
  have exp (i : Fin n) : ((1 + X i) ^ a i : MvPolynomial (Fin n) ℤ) = ∑ b, F i b := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [← Fin.sum_univ_eq_sum_range]
  let d := Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val + a i)
  let top (i : Fin n) := Fin.last (a i)
  let s (b : ∀ i, Fin (a i + 1)) := Finsupp.equivFunOnFinite.symm (fun i => (b i).val)
  have term (b : ∀ i, Fin (a i + 1)) :
      (K * ∏ i, F i (b i)).coeff d =
        K.coeff (d - s b) * ↑(∏ i, (a i).choose (b i).val) := by
    have hle : s b ≤ d := by
      intro i
      change (b i).val ≤ i.val + a i
      have := (b i).isLt
      omega
    dsimp only [F]
    rw [multiply (fun i => (b i).val) (fun i => (a i).choose (b i).val),
      coeff_mul_monomial', ite_eq_left hle]
  change (K * ∏ i, (1 + X i) ^ a i).coeff d = 1
  simp only [exp, Fintype.prod_sum F, mul_sum, coeff_sum, term]
  rw [sum_eq_single_of_mem top (mem_univ _)]
  · have he : d - s top = Finsupp.equivFunOnFinite.symm Fin.val := by
      ext i
      simp [d, top, s]
    simp [he, lead, top]
  intro b _ hne
  suffices K.coeff (d - s b) = 0 by rw [this, zero_mul]
  by_contra hnz
  have inj : Function.Injective (d - s b : Fin n →₀ ℕ) := by
    intro i j hij
    by_contra ne
    exact hnz (repeated K halt _ i j ne hij)
  have form (i : Fin n) : (d - s b) i = i.val + a i - (b i).val := by simp [d, s]
  apply hne
  funext i
  apply Fin.ext
  have he := forced (d - s b : Fin n →₀ ℕ)
    (by intro j; rw [form]; have := (b j).isLt; omega)
    (by intro j; rw [form]; unfold a; omega) inj i
  rw [form] at he
  change (b i).val = a i
  have := (b i).isLt
  unfold a at *
  omega

end Amrr
