module

public import Hager.Basic

@[expose] public section

noncomputable section

namespace Hager

open Polynomial Finset

/-- The node polynomial with the factor corresponding to node `i` removed. -/
def omitted {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ k ∈ univ.erase i, (X - C (t k))

theorem omitted_monic {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : (omitted t i).Monic :=
  monic_prod_of_monic _ _ (fun k _ => monic_X_sub_C (t k))

theorem omitted_natDegree {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    (omitted t i).natDegree = n - 1 := by
  rw [omitted, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (t k))]
  simp [card_erase_of_mem (mem_univ i)]

theorem nodes_factor {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    nodes t = omitted t i * (X - C (t i)) :=
  (prod_erase_mul univ (fun k => X - C (t k)) (mem_univ i)).symm

theorem nodes_eval {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : (nodes t).eval (t i) = 0 := by
  rw [nodes_factor t i]
  simp

theorem omitted_eval_self {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    (omitted t i).eval (t i) = (nodes t).derivative.eval (t i) := by
  rw [nodes_factor t i, derivative_mul]
  simp

theorem omitted_eval_other {n : ℕ} (t : Fin n → ℝ) {i k : Fin n} (h : k ≠ i) :
    (omitted t i).eval (t k) = 0 := by
  rw [omitted, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ k⟩) (by simp)

/-- Distinct nodes are simple roots of their node polynomial. -/
theorem slope_ne {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t) (i : Fin n) :
    (nodes t).derivative.eval (t i) ≠ 0 := by
  rw [← omitted_eval_self, omitted, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro k hk
  simpa using (sub_ne_zero.mpr (fun h => (mem_erase.mp hk).1.symm (ht h)) : t i - t k ≠ 0)

theorem weight_pos {n : ℕ} {t w : Fin n → ℝ} (ht : Function.Injective t)
    (_he : Exact t w (2 * n - 1)) (i : Fin n) :
    0 < (1 : ℝ) * ((nodes t).derivative.eval (t i)) ^ 2 := by
  simpa using sq_pos_of_ne_zero (slope_ne ht i)

private theorem factors_natDegree_le {n : ℕ} (t : Fin n → ℝ) (s : Finset (Fin n)) :
    (∏ k ∈ s, (X - C (t k))).natDegree ≤ s.card :=
  (natDegree_prod_le s _).trans (by simp)

private theorem omitted_sub_natDegree_le {n : ℕ} (t : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    (omitted t i - omitted t j).natDegree ≤ n - 2 := by
  let p : ℝ[X] := ∏ k ∈ (univ.erase i).erase j, (X - C (t k))
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm, mem_univ j⟩
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨h, mem_univ i⟩
  have hpi : omitted t i = p * (X - C (t j)) :=
    (prod_erase_mul (univ.erase i) (fun k => X - C (t k)) hj).symm
  have hpj : omitted t j = p * (X - C (t i)) := by
    dsimp only [p]
    rw [erase_right_comm]
    exact (prod_erase_mul (univ.erase j) (fun k => X - C (t k)) hi).symm
  have hfactor : omitted t i - omitted t j = p * C (t i - t j) := by
    rw [hpi, hpj, map_sub]
    ring
  rw [hfactor]
  apply natDegree_mul_le.trans
  simp only [natDegree_C, add_zero]
  exact (factors_natDegree_le t _).trans (by
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega)

/-- The node-slope formula has the same constant at every node of an exact rule. -/
theorem weight_identity {n : ℕ} {t w : Fin n → ℝ} (_ht : Function.Injective t)
    (he : Exact t w (2 * n - 1)) (i j : Fin n) :
    w i * ((1 - (t i) ^ 2) * ((nodes t).derivative.eval (t i)) ^ 2) =
      w j * ((1 - (t j) ^ 2) * ((nodes t).derivative.eval (t j)) ^ 2) := by
  by_cases hij : i = j
  · rw [hij]
  have hn : 2 ≤ n := by
    by_contra! h
    exact hij (Fin.ext (by omega))
  let a : ℝ[X] := 1 - X ^ 2
  let p : ℝ[X] := a * nodes t * (omitted t i - omitted t j)
  have ha : a.natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    simp
  have hnodes : (nodes t).natDegree ≤ n := by
    simp [nodes]
  have hp : p.derivative.natDegree ≤ 2 * n - 1 := by
    have hprod : p.natDegree ≤ 2 + n + (n - 2) :=
      natDegree_mul_le_of_le (natDegree_mul_le_of_le ha hnodes) (omitted_sub_natDegree_le t hij)
    exact (natDegree_derivative_le p).trans (by omega)
  have hint : (∫ x in (-1 : ℝ)..1, p.derivative.eval x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
      (p.derivative.differentiable.continuous.intervalIntegrable _ _)]
    simp [p, a]
  let f (k : Fin n) := w k * ((1 - (t k) ^ 2) * (nodes t).derivative.eval (t k))
  let g (k : Fin n) := w k * ((1 - (t k) ^ 2) * ((nodes t).derivative.eval (t k)) ^ 2)
  have heval (k : Fin n) : w k * p.derivative.eval (t k) =
      f k * (omitted t i).eval (t k) - f k * (omitted t j).eval (t k) := by
    simp [p, a, f, derivative_mul, nodes_eval]
    ring
  have hterm (l k : Fin n) : f k * (omitted t l).eval (t k) = if k = l then g k else 0 := by
    by_cases h : k = l
    · subst l
      simp only [omitted_eval_self, ite_true, f, g]
      ring
    · simp [h, omitted_eval_other t h]
  have hsum := he p.derivative hp
  rw [hint] at hsum
  simp_rw [heval, hterm, sum_sub_distrib] at hsum
  simpa [g] using sub_eq_zero.mp hsum.symm

end Hager
