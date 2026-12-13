module

public import Hager.Weight
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace Hager
open Polynomial Finset

variable {n : ℕ} {t w : Fin n → ℝ}

theorem node_degree (t : Fin n → ℝ) : (nodes t).natDegree = n := by
  cases n with
  | zero => simp [nodes]
  | succ n =>
    rw [nodes_factor t 0, natDegree_mul (omitted_monic t 0).ne_zero (X_sub_C_ne_zero _),
      omitted_natDegree, natDegree_X_sub_C]
    omega

def op (g : ℝ[X]) := derivative ((1-X^2) * derivative g)

/-- Exact quadrature applied to a vanishing boundary term gives the
Legendre differential equation at every node. -/
theorem equation_at (ht : Function.Injective t) (hw : ∀ i, 0 < w i)
    (he : Exact t w (2*n-1)) (i : Fin n) : (op (nodes t)).eval (t i) = 0 := by
  let q := omitted t i
  let h : ℝ[X] := (1-X^2) * q^2
  have hn : 0 < n := Fin.pos i
  have hdeg : h.derivative.natDegree ≤ 2*n-1 := by
    apply (natDegree_derivative_le _).trans
    have ha : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hq : (q^2).natDegree = 2*(n-1) := by rw [natDegree_pow, omitted_natDegree]
    have hm : h.natDegree ≤ 2 + 2*(n-1) := natDegree_mul_le_of_le ha hq.le
    omega
  have hz : (∫ x in (-1 : ℝ)..1, h.derivative.eval x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.hasDerivAt x)
      (h.derivative.differentiable.continuous.intervalIntegrable _ _)]
    simp [h]
  rw [he _ hdeg, sum_eq_single i] at hz
  · have hei : h.derivative.eval (t i) = (op (nodes t)).eval (t i) * q.eval (t i) := by
      rw [nodes_factor t i]
      simp [h, op, q, derivative_mul, derivative_pow]
      ring
    rw [hei] at hz
    apply (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hw i).ne')).resolve_right
    rw [show q = omitted t i from rfl, omitted_eval_self]
    exact slope_ne ht i
  · intro k _ hk
    simp [h, q, derivative_mul, derivative_pow, omitted_eval_other t hk]
  · simp

/-- The operator preserves degree. Its value on g vanishes at all roots,
so it is a scalar multiple of g. -/
theorem equation (hn : 0 < n) (ht : Function.Injective t) (hw : ∀ i, 0 < w i)
    (he : Exact t w (2*n-1)) : ∃ c : ℝ, op (nodes t) = C c * nodes t := by
  let g := nodes t
  have hg : g.natDegree = n := node_degree t
  have hlead : g.coeff n = 1 := by
    have hm : g.Monic := monic_prod_X_sub_C t univ
    rw [← hg]
    exact hm
  have hop : (op g).natDegree ≤ n := by
    apply (natDegree_derivative_le _).trans
    have ha : (1-X^2 : ℝ[X]).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (by simp)
    have hp := natDegree_mul_le_of_le ha (natDegree_derivative_le g)
    omega
  let c := (op g).coeff n
  let r := op g - C c * g
  have hr : r.natDegree ≤ n := (natDegree_sub_le _ _).trans
    (max_le hop ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add, hg])))
  have hcoef : r.coeff n = 0 := by simp [r, coeff_C_mul, hlead, c]
  have hr' : r.natDegree < n := by
    by_contra! h
    have e : r.natDegree = n := by omega
    rw [← e] at hcoef
    have hz : r = 0 := leadingCoeff_eq_zero.mp hcoef
    rw [hz, natDegree_zero] at e
    omega
  refine ⟨c, sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero r ht ?_ ?_)⟩
  · intro i
    simp [r, g, equation_at ht hw he i, nodes_eval]
  · simpa using hr'

end Hager
