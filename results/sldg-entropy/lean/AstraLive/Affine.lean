import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1600000

theorem SLDGEntropy.affine_loss :
  let positive := fun (u : ℝ → ℝ) => ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x
  let entropy := fun (u : ℝ → ℝ) => -(∫ x in (0 : ℝ)..1, u x * Real.log (u x))
  let moments := fun (p : ℕ) (t : ℝ) (prev curr out : ℝ → ℝ) =>
    ∀ k : ℕ, k ≤ p →
      (∫ x in (0 : ℝ)..1, x ^ k * out x) =
        (∫ x in (0 : ℝ)..t, x ^ k * prev (1 + x - t)) +
        (∫ x in t..1, x ^ k * curr (x - t))
  let f := fun x : ℝ => 1 + 9 * x
  let g := fun x : ℝ => 7 - 6 * x
  let u := fun x : ℝ => (161 + 4278 * x) / 512
  let v := fun x : ℝ => (4439 - 3750 * x) / 512
  positive f ∧ positive g ∧ positive u ∧ positive v ∧
    moments 1 (1 / 8) g f u ∧ moments 1 (1 / 8) f g v ∧
    entropy u + entropy v < entropy f + entropy g - 3 / 100 := by
  intro positive entropy moments f g u v
  have lin (a b l r : ℝ) (k : ℕ) :
      (∫ x in l..r, x ^ k * (a + b * x)) =
      a * ((r ^ (k + 1) - l ^ (k + 1)) / (k + 1)) +
      b * ((r ^ (k + 2) - l ^ (k + 2)) / (k + 2)) := by
    have e : (fun x : ℝ => x ^ k * (a + b * x)) =
        fun x => a * x ^ k + b * x ^ (k + 1) := by funext x; ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    · push_cast
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have pf : positive f := by intro x hx; dsimp [f]; linarith [hx.1]
  have pg : positive g := by intro x hx; dsimp [g]; linarith [hx.2]
  have pu : positive u := by intro x hx; dsimp [u]; linarith [hx.1]
  have pv : positive v := by intro x hx; dsimp [v]; linarith [hx.2]
  refine ⟨pf, pg, pu, pv, ?_, ?_, ?_⟩
  · intro k hk
    have e₁ (x : ℝ) : u x = 161 / 512 + 4278 / 512 * x := by dsimp [u]; ring
    have e₂ (x : ℝ) : g (1 + x - 1 / 8) = 7 / 4 + (-6) * x := by dsimp [g]; ring
    have e₃ (x : ℝ) : f (x - 1 / 8) = -1 / 8 + 9 * x := by dsimp [f]; ring
    simp_rw [e₁, e₂, e₃, lin]
    interval_cases k <;> norm_num
  · intro k hk
    have e₁ (x : ℝ) : v x = 4439 / 512 + (-3750 / 512) * x := by dsimp [v]; ring
    have e₂ (x : ℝ) : f (1 + x - 1 / 8) = 71 / 8 + 9 * x := by dsimp [f]; ring
    have e₃ (x : ℝ) : g (x - 1 / 8) = 31 / 4 + (-6) * x := by dsimp [g]; ring
    simp_rw [e₁, e₂, e₃, lin]
    interval_cases k <;> norm_num
  let G (x : ℝ) := x ^ 2 * (Real.log x - 1 / 2) / 2
  have formula (h : ℝ → ℝ) (d : ℝ) (hd : d ≠ 0) (hp : positive h)
      (dh : ∀ x, HasDerivAt h d x) :
      entropy h = -((G (h 1) - G (h 0)) / d) := by
    have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
    have der : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => G (h t) / d) (h x * Real.log (h x)) x := by
      intro x hx
      have hx' := (hp x (by simpa [Set.uIcc_of_le zero_le_one] using hx)).ne'
      convert ((((dh x).pow 2).mul (((dh x).log hx').sub_const (1 / 2))).div_const 2).div_const d using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt der
      ((Real.continuous_mul_log.comp hc).intervalIntegrable _ _)
    dsimp [entropy]
    rw [hi, sub_div]
  have df (x : ℝ) : HasDerivAt f 9 x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 9).const_add 1
  have dg (x : ℝ) : HasDerivAt g (-6) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 6).const_sub 7
  have du (x : ℝ) : HasDerivAt u (4278 / 512) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul 4278).const_add 161).div_const 512
  have dv (x : ℝ) : HasDerivAt v (-3750 / 512) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul 3750).const_sub 4439).div_const 512
  rw [formula _ _ (by norm_num) pu du, formula _ _ (by norm_num) pv dv,
      formula _ _ (by norm_num) pf df, formula _ _ (by norm_num) pg dg]
  norm_num [G, f, g, u, v, Real.log_one]
  have hi2 : Real.log 2 ≤ 695 / 1000 := by
    have h := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 3
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h
    linarith only [h]
  have hi10 : Real.log 10 ≤ 3 * Real.log 2 + 223145 / 1000000 := by
    have h := Real.log_div_le_sum_range_add (x := 1 / 9) (by norm_num) (by norm_num) 3
    have e := Real.log_div (show (10 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ^ 3 ≠ 0 by norm_num)
    rw [Real.log_pow] at e
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h e
    linarith only [h, e]
  have hi7 : Real.log 7 ≤ 3 * Real.log 2 - 133531 / 1000000 := by
    have h := Real.sum_range_le_log_div (x := 1 / 15) (by norm_num) (by norm_num) 3
    have e := Real.log_div (show (2 : ℝ) ^ 3 ≠ 0 by norm_num) (show (7 : ℝ) ≠ 0 by norm_num)
    rw [Real.log_pow] at e
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h e
    linarith only [h, e]
  have lo4439 : 3 * Real.log 2 + 80418 / 1000000 ≤ Real.log (4439 / 512) := by
    have h := Real.sum_range_le_log_div (x := 343 / 8535) (by norm_num) (by norm_num) 3
    have e := Real.log_div (show (4439 / 512 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ^ 3 ≠ 0 by norm_num)
    rw [Real.log_pow] at e
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h e
    linarith only [h, e]
  have hi161 : Real.log (161 / 512) ≤ 229375 / 1000000 - 2 * Real.log 2 := by
    have h := Real.log_div_le_sum_range_add (x := 33 / 289) (by norm_num) (by norm_num) 3
    have e := Real.log_mul (show (161 / 512 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ^ 2 ≠ 0 by norm_num)
    rw [Real.log_pow] at e
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h e
    linarith only [h, e]
  have hi689 : Real.log (689 / 512) ≤ 296920 / 1000000 := by
    have h := Real.log_div_le_sum_range_add (x := 177 / 1201) (by norm_num) (by norm_num) 3
    rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0] at h
    norm_num at h
    linarith only [h]
  linarith only [hi2, hi10, hi7, lo4439, hi161, hi689]
