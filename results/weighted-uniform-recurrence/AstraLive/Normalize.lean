import AstraLive.Moment
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set Filter Topology
namespace URec
open MeasureTheory

private theorem rotate (u : ℂ) (hu : ‖u‖ = 1) (f : ℂ → ℂ) :
    (∫ z : ℂ, f (u * z)) = ∫ z, f z := by
  have h : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  let L : ℂ →ₗᵢ[ℝ] ℂ := {
    toFun := fun z => u * z
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun r z => by
      simp only [RingHom.id_apply, Complex.real_smul]
      ring
    norm_map' := fun z => by simp [hu] }
  let E := LinearIsometryEquiv.ofSurjective L (fun z => ⟨u⁻¹ * z, mul_inv_cancel_left₀ h z⟩)
  exact E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding f

private theorem change_scalar (c : ℂ) (hc : c ≠ 0) (f : ℂ → ℂ) :
    (∫ z : ℂ, f (c⁻¹ * z)) = ‖c‖ ^ 2 • ∫ z, f z := by
  let u := c⁻¹ * (‖c‖ : ℂ)
  have hr : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hu : ‖u‖ = 1 := by
    simp [u, norm_inv, hr.ne']
  have he (z : ℂ) : c⁻¹ * z = (‖c‖⁻¹ : ℝ) • (u * z) := by
    have h : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.real_smul, Complex.ofReal_inv]
    unfold u
    field_simp
  simp_rw [he]
  have h := rotate u hu (fun z => f ((‖c‖⁻¹ : ℝ) • z))
  refine h.trans ?_
  simpa only [Complex.finrank_real_complex] using
    Measure.integral_comp_inv_smul_of_nonneg volume f hr.le

theorem covariance {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (a : X → ℝ) (c : ℂ) (hc : c ≠ 0) (y : X) :
    moment a (c • y) = c * (‖c‖^2 • moment a y) := by
  have he (z : ℂ) : kernel a (c • y) z = c * kernel a y (c⁻¹ * z) := by
    unfold kernel
    rw [mul_inv_rev, smul_smul, inv_inv, ← mul_assoc c, mul_inv_cancel_left₀ hc]
  unfold moment
  simp_rw [he]
  rw [integral_const_mul, change_scalar c hc]

def linearize (z : ℂ) : ℂ := ‖z‖ ^ ((-2:ℝ)/3) • z

private theorem linearize_norm (z : ℂ) : ‖linearize z‖ = ‖z‖ ^ ((1:ℝ)/3) := by
  by_cases hz : z = 0
  · simp [linearize, hz]
  rw [linearize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  conv_lhs => rhs; rw [← Real.rpow_one ‖z‖]
  rw [← Real.rpow_add (norm_pos_iff.mpr hz)]
  norm_num

private theorem linearize_cont : Continuous linearize := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    change Tendsto linearize (𝓝 0) (𝓝 (linearize 0))
    rw [show linearize 0 = 0 by simp [linearize]]
    have h := ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/3)).comp
      (continuous_norm (E := ℂ))).tendsto 0
    have hh : Tendsto (fun x : ℂ => ‖x‖ ^ ((1:ℝ)/3)) (𝓝 0) (𝓝 0) := by
      change Tendsto (fun x : ℂ => ‖x‖ ^ ((1:ℝ)/3)) (𝓝 0)
        (𝓝 (‖(0:ℂ)‖ ^ ((1:ℝ)/3))) at h
      rw [norm_zero, Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] at h
      exact h
    exact squeeze_zero_norm (fun x => (linearize_norm x).le) hh
  exact ((Real.continuousAt_rpow_const ‖z‖ (-2/3)
    (Or.inl (norm_ne_zero_iff.mpr hz))).comp (continuous_norm.continuousAt)).smul continuousAt_id

private theorem linearize_cov (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    linearize (c * (‖c‖^2 • z)) = c * linearize z := by
  have h : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr : (‖c‖^3) ^ ((-2:ℝ)/3) = (‖c‖^2)⁻¹ := by
    rw [← Real.rpow_natCast_mul h.le, show (↑(3:ℕ) : ℝ) * (-2/3) = -(↑(2:ℕ) : ℝ) by norm_num,
      Real.rpow_neg h.le, Real.rpow_natCast]
  have he : ‖c * (‖c‖^2 • z)‖ = ‖c‖^3 * ‖z‖ := by
    rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  rw [linearize, linearize, he, Real.mul_rpow (by positivity) (by positivity), hr]
  have h' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp

theorem observation {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (x : X) (hx : x ≠ 0) :
    ∃ f : X → ℂ, Continuous f ∧ f x = 1 ∧ ∀ (c : ℂ) y, f (c • y) = c * f y := by
  obtain ⟨a, ha, hax, hb, hz, hr⟩ := scalar_cutoff x hx
  let b := linearize ∘ moment a
  have hbx : b x ≠ 0 := by
    rw [← norm_ne_zero_iff, show b x = linearize (moment a x) from rfl, linearize_norm]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (moment_ne ha hb hz x hax hr)) _).ne'
  have hbc := linearize_cont.comp (continuous_moment ha hb hz)
  refine ⟨fun y => b y / b x, hbc.div_const _, div_self hbx, ?_⟩
  intro c y
  by_cases hc : c = 0
  · have he : moment a 0 = 0 := by
      have hzero : a 0 = 0 := hz.self_of_nhds
      simp [moment, kernel, hzero]
    simp [hc, b, he, linearize]
  change linearize (moment a (c • y)) / _ = _
  rw [covariance a c hc, linearize_cov c hc, mul_div_assoc]
  rfl

end URec
