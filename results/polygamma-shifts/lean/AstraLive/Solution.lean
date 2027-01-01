import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem LiangZhengWan.half_shift :
    (let ψ := deriv (fun x : ℝ => Real.log (Real.Gamma x))
     let G := Real.sqrt (Real.Gamma (7 / 2) / Real.Gamma (3 / 2))
     let Φ := (ψ 3 - ψ 1) / 2
     1 < G * Φ ∧ (G * Φ) ^ 2 = 135 / 64) ∧
    (∀ (a b ν : ℝ) (F Q : ℝ → ℝ), a < b →
      (∀ u ∈ Set.Icc a b, DifferentiableAt ℝ F u) →
      (∀ u ∈ Set.Icc a b, DifferentiableAt ℝ Q u) →
      (∀ u ∈ Set.Ioo a b, Real.exp (-ν * deriv F u) < deriv Q u) →
      1 < Real.exp (ν * ((F b - F a) / (b - a))) * ((Q b - Q a) / (b - a))) := by
  constructor
  · intro ψ G Φ
    let L : ℝ → ℝ := fun x => Real.log (Real.Gamma x)
    have dL (x : ℝ) (hx : 0 < x) : HasDerivAt L (ψ x) x := by
      have hΓ : DifferentiableAt ℝ Real.Gamma x :=
        Real.differentiableAt_Gamma fun m =>
          ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m)) hx)
      exact (hΓ.log (Real.Gamma_pos_of_pos hx).ne').hasDerivAt
    have shift (x : ℝ) (hx : 0 < x) : ψ (x + 1) = x⁻¹ + ψ x := by
      have h₁ : HasDerivAt (fun z : ℝ => L (z + 1)) (ψ (x + 1)) x := by
        simpa only [Function.comp_def, mul_one] using
          (dL (x + 1) (by linarith)).comp x ((hasDerivAt_id' x).add_const 1)
      have h₂ : HasDerivAt (fun z : ℝ => L (z + 1)) (x⁻¹ + ψ x) x := by
        apply ((Real.hasDerivAt_log hx.ne').add (dL x hx)).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hx] with z hz
        change Real.log (Real.Gamma (z + 1)) = Real.log z + Real.log (Real.Gamma z)
        rw [Real.Gamma_add_one hz.ne', Real.log_mul hz.ne' (Real.Gamma_pos_of_pos hz).ne']
      exact h₁.unique h₂
    have h₁ := shift 1 (by norm_num)
    have h₂ := shift 2 (by norm_num)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_one] at h₁
    rw [show (2 : ℝ) + 1 = 3 by norm_num, ← one_div] at h₂
    have hΦ : Φ = 3 / 4 := by
      change (ψ 3 - ψ 1) / 2 = 3 / 4
      linarith only [h₁, h₂]
    have hratio : Real.Gamma (7 / 2) / Real.Gamma (3 / 2) = 15 / 4 := by
      apply (div_eq_iff (Real.Gamma_pos_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)).ne').mpr
      rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num,
          Real.Gamma_add_one (show (5 : ℝ) / 2 ≠ 0 by norm_num),
          show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
          Real.Gamma_add_one (show (3 : ℝ) / 2 ≠ 0 by norm_num)]
      ring
    have hG : G ^ 2 = 15 / 4 := by
      dsimp only [G]
      rw [hratio, Real.sq_sqrt (by norm_num)]
    have hsq : (G * Φ) ^ 2 = 135 / 64 := by
      rw [mul_pow, hG, hΦ]
      norm_num
    refine ⟨?_, hsq⟩
    have hnn : 0 ≤ G * Φ := mul_nonneg (Real.sqrt_nonneg _) (by rw [hΦ]; norm_num)
    by_contra h
    have hs := pow_le_pow_left₀ hnn (le_of_not_gt h) 2
    rw [hsq] at hs
    norm_num at hs
  · intro a b ν F Q hab hF hQ h
    let c := (F b - F a) / (b - a)
    let A := Real.exp (ν * c)
    let H : ℝ → ℝ := fun u => A * Q u + ν * F u
    let D : ℝ → ℝ := fun u => A * deriv Q u + ν * deriv F u
    have dH (u : ℝ) (hu : u ∈ Set.Icc a b) : HasDerivAt H (D u) u :=
      ((hQ u hu).hasDerivAt.const_mul A).add ((hF u hu).hasDerivAt.const_mul ν)
    have hcont : ContinuousOn H (Set.Icc a b) :=
      fun u hu => (dH u hu).continuousAt.continuousWithinAt
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope H D hab hcont
      (fun z hz => dH z ⟨hz.1.le, hz.2.le⟩)
    have hbnd : 1 + ν * c < D u := by
      have hv := mul_lt_mul_of_pos_left (h u hu) (show 0 < A from Real.exp_pos _)
      have hz : A * Real.exp (-ν * deriv F u) = Real.exp (ν * c - ν * deriv F u) := by
        dsimp only [A]
        rw [← Real.exp_add, neg_mul, sub_eq_add_neg]
      rw [hz] at hv
      change 1 + ν * c < A * deriv Q u + ν * deriv F u
      linarith only [hv, Real.add_one_le_exp (ν * c - ν * deriv F u)]
    have hs : (H b - H a) / (b - a) = A * ((Q b - Q a) / (b - a)) + ν * c := by
      dsimp only [H, c]
      ring
    rw [he, hs] at hbnd
    change 1 < A * ((Q b - Q a) / (b - a))
    linarith only [hbnd]
