module

public import Hager.Equation

@[expose] public section
noncomputable section
namespace Hager
open Polynomial Finset

variable {n : ℕ} {t w : Fin n → ℝ}

def energy (g : ℝ[X]) (c : ℝ) := (1 - X^2) * g.derivative^2 - C c * g^2

theorem energy_deriv {g : ℝ[X]} {c : ℝ} (hg : op g = C c * g) :
    (energy g c).derivative = 2 * X * g.derivative^2 := by
  calc
    _ = 2 * X * g.derivative^2 + 2 * g.derivative * (op g - C c * g) := by
      simp [energy, op, derivative_mul, derivative_pow, map_ofNat]
      ring
    _ = _ := by rw [hg]; ring

theorem energy_mono {g : ℝ[X]} {c : ℝ} (hg : op g = C c * g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (energy g c).eval a ≤ (energy g c).eval b := by
  rw [← sub_nonneg, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (energy g c).eval x) (f' := fun x => (energy g c).derivative.eval x)
    (fun x _ => (energy g c).hasDerivAt x)
    ((energy g c).derivative.differentiable.continuous.intervalIntegrable a b)]
  apply intervalIntegral.integral_nonneg hab
  intro u hu
  rw [energy_deriv hg]
  have h := ha.trans hu.1
  simp only [eval_mul, eval_ofNat, eval_X, eval_pow]
  positivity

theorem magnitude_pos (ht : Function.Injective t) (hb : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    (i : Fin n) : 0 < (1-(t i)^2)*((nodes t).derivative.eval (t i))^2 := by
  have h := mul_pos (sub_pos.mpr (hb i).2) (sub_pos.mpr (hb i).1)
  exact mul_pos (by nlinarith) (sq_pos_of_ne_zero (slope_ne ht i))

/-- On the nonnegative side, Gaussian weights decrease as nodes increase. -/
theorem weight_mono (ht : Function.Injective t) (hb : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    (hw : ∀ i, 0 < w i) (he : Exact t w (2*n-1))
    {i j : Fin n} (hi : 0 ≤ t i) (hij : t i ≤ t j) : w j ≤ w i := by
  obtain ⟨c, hc⟩ := equation (Fin.pos i) ht hw he
  have h := energy_mono hc hi hij
  simp only [energy, eval_sub, eval_mul, eval_pow, eval_one, eval_X, nodes_eval,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  apply le_of_mul_le_mul_right _ (magnitude_pos ht hb i)
  rw [weight_identity ht he i j]
  exact mul_le_mul_of_nonneg_left h (hw _).le

theorem reflect_exact {d : ℕ} (he : Exact t w d) : Exact (fun i => -t i) w d := by
  intro q hq
  have h := he (q.comp (-X)) (natDegree_comp_le.trans (by simpa using hq))
  simp only [eval_comp, eval_neg, eval_X] at h
  rw [intervalIntegral.integral_comp_neg (fun x => q.eval x), neg_neg] at h
  exact h

/-- Reflect a polynomial positive on the nodes to compare the two endpoints. -/
theorem opposite_bound (ht : Function.Injective t) (hw : ∀ i, 0 < w i)
    (he : Exact t w (2*n-1)) (j : Fin n) (hj : ∀ i, t i ≤ t j) (i : Fin n) :
    -t i ≤ t j := by
  let q := (C (t j) + X) * (omitted t i)^2
  have hd : q.natDegree ≤ 2*n-1 := by
    have hn := Fin.pos i
    have ha : (C (t j) + X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    have hb : ((omitted t i)^2).natDegree = 2 * (n-1) := by
      rw [natDegree_pow, omitted_natDegree]
    exact (natDegree_mul_le_of_le ha hb.le).trans (by omega)
  have h : 0 ≤ (∫ x in (-1 : ℝ)..1, q.eval x) := by
    rw [reflect_exact he q hd]
    apply sum_nonneg
    intro k _
    simp only [q, eval_mul, eval_add, eval_C, eval_X, eval_pow]
    exact mul_nonneg (hw k).le (mul_nonneg (by linarith [hj k]) (sq_nonneg _))
  rw [he q hd, sum_eq_single i] at h
  · simp only [q, eval_mul, eval_add, eval_C, eval_X, eval_pow, omitted_eval_self] at h
    have hp := nonneg_of_mul_nonneg_right h (hw i)
    have he' := nonneg_of_mul_nonneg_left hp (sq_pos_of_ne_zero (slope_ne ht i))
    linarith
  · intro k _ hk
    simp [q, omitted_eval_other t hk]
  · simp

end Hager
