import AstraLive.Bes
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace PortField


theorem envelope (k : ℝ) (hk : 0 < k) (hk' : k < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0:ℝ) π,
      cos x - 1 ≤ -(k^2/2)*x^2 ∨ cos x - 1 ≤ -c := by
  let d := min (min 1 π) (1-k^2)
  have hd : 0 < d := lt_min (lt_min zero_lt_one pi_pos) (by nlinarith)
  have h1 := (min_le_left (min 1 π) (1-k^2)).trans (min_le_left _ _)
  have h2 : d ≤ 1-k^2 := min_le_right _ _
  have ne (x : ℝ) (hx : 0 ≤ x) (h : x ≤ d) : cos x - 1 ≤ -(k^2/2)*x^2 := by
    have hb := (abs_le.mp (cos_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx]; exact h.trans h1))).2
    rw [abs_of_nonneg hx] at hb
    have h3 : x^2 ≤ 1-k^2 := (show x^2 ≤ x by nlinarith [h.trans h1]).trans (h.trans h2)
    nlinarith only [hb,mul_le_mul_of_nonneg_left h3 (sq_nonneg x),sq_nonneg (x^2)]
  refine ⟨k^2/2*d^2,by positivity,?_⟩
  intro x hx
  rcases le_total x d with h|h
  · exact Or.inl (ne x hx.1 h)
  right
  linarith only [ne d hd.le le_rfl,cos_le_cos_of_nonneg_of_le_pi hd.le hx.2 h]

private theorem tail (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, exp (-(c*s))*√(2*π*s) ≤ ε := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2*π/c)).comp
    (tendsto_id.const_mul_atTop hc)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_ge_atTop (1/(2*π))] with s hs h1
  have hh : 1 ≤ 2*π*s := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp h1
  have hl : √(2*π*s) ≤ 2*π*s := by
    have hsq := sq_sqrt (show 0 ≤ 2*π*s by linarith)
    nlinarith
  apply (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans
  apply le_trans _ (le_of_lt hs)
  simp only [Function.comp_apply,id_eq,pow_one]
  apply le_of_eq
  field_simp

private theorem short (k c s : ℝ) (hk : 0 < k) (hs : 0 < s)
    (h : ∀ x ∈ Icc (0:ℝ) π, cos x - 1 ≤ -(k^2/2)*x^2 ∨ cos x - 1 ≤ -c) :
    exp (-s)*angle 0 s ≤ √(π/(s*(k^2/2)))/2 + π*exp (-(c*s)) := by
  let b := s*(k^2/2)
  have hb : 0 < b := by unfold b; positivity
  let g := fun x : ℝ => exp (-b*x^2)
  have hi : Integrable g volume := integrable_exp_neg_mul_sq hb
  have hI : IntervalIntegrable g volume 0 π := hi.intervalIntegrable
  simp only [angle,pow_zero,one_mul,← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ x in (0:ℝ)..π, (g x + exp (-(c*s))) := by
      apply intervalIntegral.integral_mono_on pi_pos.le _ (hI.add intervalIntegrable_const)
      · intro x hx
        rw [← exp_add]
        rcases h x hx with h|h
        · apply le_add_of_le_of_nonneg _ (exp_pos _).le
          apply exp_le_exp.mpr
          unfold b
          nlinarith only [mul_le_mul_of_nonneg_left h hs.le]
        apply le_add_of_nonneg_of_le (exp_pos _).le
        apply exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left h hs.le]
      exact (show Continuous (fun x => exp (-s)*exp (s*cos x)) by fun_prop).intervalIntegrable _ _
    _ ≤ _ := by
      rw [intervalIntegral.integral_add hI intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      apply add_le_add_left
      rw [intervalIntegral.integral_of_le pi_pos.le,← integral_gaussian_Ioi]
      exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (exp_pos _).le)
        (ae_of_all _ fun _ hx => hx.1)

private theorem gauss_const (s k : ℝ) (hs : 0 < s) (hk : 0 < k) :
    √(π/(s*(k^2/2)))/2 * √(2*π*s) = π/k := by
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  have hrad : 0 ≤ π / (s * (k ^ 2 / 2)) :=
    (div_pos Real.pi_pos (mul_pos hs (div_pos (pow_pos hk 2) h2))).le
  have hq : 0 ≤ 2 * π / k :=
    (div_pos (mul_pos h2 Real.pi_pos) hk).le
  have hprod : π / (s * (k ^ 2 / 2)) * (2 * π * s) = (2 * π / k) ^ 2 := by
    field_simp
  rw [div_mul_eq_mul_div, ← Real.sqrt_mul hrad, hprod, Real.sqrt_sq hq]
  ring

theorem bessel_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, exp (-s) * angle 0 s * √(2*π*s) ≤ (1+ε)*π := by
  let k := 1/(1+ε/2)
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨c,hc,h⟩ := envelope k hk hk'
  filter_upwards [tail c (ε/2) hc (by positivity),eventually_gt_atTop 0] with s ht hs
  apply (mul_le_mul_of_nonneg_right (short k c s hk hs h) (sqrt_nonneg _)).trans
  rw [add_mul,gauss_const s k hs hk,mul_assoc π]
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht pi_pos.le)).trans
  unfold k
  rw [one_div,div_inv_eq_mul]
  exact le_of_eq (by ring)


end PortField
end
