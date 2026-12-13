module

public import Hager.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace Hager
open Polynomial MeasureTheory Finset

variable {n : ℕ} {t w : Fin n → ℝ} {a b : ℝ}

theorem Exact.total {d : ℕ} (he : Exact t w d) : ∑ i, w i = 2 := by
  have h := he 1 (by simp)
  simpa [one_add_one_eq_two] using h.symm

/-- A nonnegative square can be integrated on the full interval, even when
the target integral is taken only on [a,b]. -/
theorem square_limit (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (q : ℝ[X]) (m : ℝ) :
    2*(1-m) * (∫ x in a..b, q.eval x) - (b-a)*(1-m^2) ≤
      ∫ x in (-1 : ℝ)..1, (q.eval x - m)^2 := by
  have hq : Continuous (fun x : ℝ => q.eval x) := q.differentiable.continuous
  have hs : Continuous (fun x : ℝ => (q.eval x - m)^2) :=
    (hq.sub continuous_const).pow 2
  have h₁ := intervalIntegral.integral_mono_on hab
    ((continuous_const.mul hq |>.sub continuous_const).intervalIntegrable
      (μ := volume) a b) (hs.intervalIntegrable a b)
    (f := fun x => 2*(1-m)*q.eval x - (1-m^2))
    (fun x _ => by nlinarith [sq_nonneg (q.eval x - 1)])
  rw [intervalIntegral.integral_sub (f := fun x => 2*(1-m)*q.eval x) (g := fun _ => 1-m^2)
      ((continuous_const.mul hq).intervalIntegrable a b) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at h₁
  have hl : 0 ≤ ∫ x in (-1 : ℝ)..a, (q.eval x - m)^2 :=
    intervalIntegral.integral_nonneg ha (fun _ _ => sq_nonneg _)
  have hr : 0 ≤ ∫ x in b..(1 : ℝ), (q.eval x - m)^2 :=
    intervalIntegral.integral_nonneg hb (fun _ _ => sq_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hs.intervalIntegrable (-1) a) (hs.intervalIntegrable a 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hs.intervalIntegrable a b) (hs.intervalIntegrable b 1)]
  linarith

theorem quadrature_upper (ht : Function.Injective t)
    (he : Exact t w (2*n-2)) (hw : ∀ i, 0 ≤ w i)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {D : ℝ}
    (hd : b-a ≤ D) (hdw : ∀ i, 2-w i ≤ D)
    (q : ℝ[X]) (hq : q.natDegree < n) (hv : ∀ i, |q.eval (t i)| ≤ 1) :
    (∫ x in a..b, q.eval x) ≤ D := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨j, _, hmin⟩ := exists_min_image univ (fun i => q.eval (t i)) univ_nonempty
  let m := q.eval (t j)
  have hlo : -1 ≤ m := (abs_le.mp (hv j)).1
  have hhi : m ≤ 1 := (abs_le.mp (hv j)).2
  rcases hhi.eq_or_lt with hm | hm
  · have heq : q - 1 = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
      · intro i
        have hi : m ≤ q.eval (t i) := hmin i (mem_univ i)
        rw [eval_sub, eval_one]
        linarith [(abs_le.mp (hv i)).2]
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hq (by simpa using hn))
    rw [sub_eq_zero.mp heq]
    simpa [intervalIntegral.integral_const] using hd
  have sqbound : (∫ x in (-1 : ℝ)..1, (q.eval x - m)^2) ≤ (2 - w j)*(1-m)^2 := by
    have hdeg : ((q - C m)^2).natDegree ≤ 2*n-2 := by
      rw [natDegree_pow]
      have hnq := natDegree_sub_le q (C m)
      rw [natDegree_C] at hnq
      omega
    have h := he ((q - C m)^2) hdeg
    simp only [eval_pow, eval_sub, eval_C] at h
    rw [h, ← sum_erase_add _ _ (mem_univ j)]
    have hwt : (∑ i ∈ univ.erase j, w i) = 2 - w j := by
      rw [eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ j), he.total]
    rw [show q.eval (t j) - m = 0 from sub_self _, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, ← hwt, sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
    have hi : m ≤ q.eval (t i) := hmin i (mem_univ i)
    exact pow_le_pow_left₀ (sub_nonneg.mpr hi)
      (by linarith [(abs_le.mp (hv i)).2]) _
  have hmain := (square_limit ha hab hb q m).trans sqbound
  have h₁ := mul_le_mul_of_nonneg_right (hdw j) (sq_nonneg (1-m))
  have h₀ := mul_nonneg (sub_nonneg.mpr hm.le) (show 0 ≤ 1+m by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1-m^2 by nlinarith)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-m) by linarith)
  linarith

theorem interval_bound (ht : Function.Injective t)
    (he : Exact t w (2*n-2)) (hw : ∀ i, 0 ≤ w i)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {D : ℝ}
    (hd : b-a ≤ D) (hdw : ∀ i, 2-w i ≤ D)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) (hn : 0 < n)
    (hv : ∀ i, |p.derivative.eval (t i)| ≤ 1) :
    |p.eval b - p.eval a| ≤ D := by
  have hq := natDegree_derivative_le p
  have hq' : p.derivative.natDegree < n := by omega
  have h := quadrature_upper ht he hw ha hab hb hd hdw p.derivative hq' hv
  have h' := quadrature_upper ht he hw ha hab hb hd hdw (-p.derivative)
    (by simpa using hq') (by simpa using hv)
  simp only [eval_neg, intervalIntegral.integral_neg] at h'
  have heq : (∫ x in a..b, p.derivative.eval x) = p.eval b - p.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x)
      (p.derivative.differentiable.continuous.intervalIntegrable a b)
  rw [← heq, abs_le]
  exact ⟨by linarith, h⟩

end Hager
