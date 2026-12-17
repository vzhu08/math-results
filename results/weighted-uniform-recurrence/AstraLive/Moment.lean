import AstraLive.Bump
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Filter Topology
namespace URec
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X] [ContinuousSMul ℂ X]

def kernel (a : X → ℝ) (y : X) (z : ℂ) : ℂ := z * (a (z⁻¹ • y) : ℂ)
def moment (a : X → ℝ) (y : X) : ℂ := ∫ z : ℂ, kernel a y z

theorem kernel_cont {a : X → ℝ} (ha : Continuous a) (hb : ∀ y, 0 ≤ a y ∧ a y ≤ 1) :
    Continuous (kernel a).uncurry := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨y, z⟩
  by_cases h : z = 0
  · subst z
    change Tendsto (kernel a).uncurry (𝓝 (y, (0:ℂ))) (𝓝 (kernel a y 0))
    rw [show kernel a y 0 = 0 by simp [kernel]]
    have h0 : Tendsto (fun t : X × ℂ => ‖t.2‖) (𝓝 (y, (0:ℂ))) (𝓝 0) := by
      simpa using (continuous_snd.tendsto (y, (0:ℂ))).norm
    refine squeeze_zero_norm ?_ h0
    intro t
    change ‖kernel a t.1 t.2‖ ≤ _
    rw [kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _).2
  unfold Function.uncurry kernel
  fun_prop (disch := exact h)

theorem uniform_support {a : X → ℝ} (hz : ∀ᶠ y in 𝓝 0, a y = 0) (y : X) :
    ∃ U ∈ 𝓝 y, ∃ K : Set ℂ, IsCompact K ∧
      ∀ u z, u ∈ U → z ∉ K → kernel a u z = 0 := by
  have hp : {t : ℂ × X | a (t.1 • t.2) = 0} ∈ 𝓝 ((0:ℂ), y) :=
    continuous_smul.continuousAt.preimage_mem_nhds (x := ((0:ℂ), y))
      (t := {z : X | a z = 0}) (by simp only [zero_smul]; exact hz)
  obtain ⟨A,hA,U,hU,hsub⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hA
  refine ⟨U,hU,Metric.closedBall 0 ε⁻¹,isCompact_closedBall _ _,?_⟩
  intro u z hu h
  have hl : ε⁻¹ < ‖z‖ := by simpa [Metric.mem_closedBall] using h
  have hi : z⁻¹ ∈ A := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_inv]
    exact (inv_lt_comm₀ ((inv_pos.mpr hε).trans hl) hε).mpr hl
  have he : a (z⁻¹ • u) = 0 := hsub (show (z⁻¹,u) ∈ A ×ˢ U from ⟨hi,hu⟩)
  simp [kernel, he]

theorem continuous_moment {a : X → ℝ} (ha : Continuous a)
    (hb : ∀ y, 0 ≤ a y ∧ a y ≤ 1) (hz : ∀ᶠ y in 𝓝 0, a y = 0) :
    Continuous (moment a) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨U,hU,K,hK,hs⟩ := uniform_support hz y
  have h : ContinuousOn (moment a) U :=
    continuousOn_integral_of_compact_support hK (kernel_cont ha hb).continuousOn hs
  exact h.continuousAt hU

set_option maxHeartbeats 700000 in
theorem moment_ne {a : X → ℝ} (ha : Continuous a) (hb : ∀ y, 0 ≤ a y ∧ a y ≤ 1)
    (hz : ∀ᶠ y in 𝓝 0, a y = 0) (x : X) (hx : a x = 1)
    (hr : ∀ z : ℂ, a (z • x) ≠ 0 → 0 < z.re) :
    moment a x ≠ 0 := by
  have hk := (kernel_cont ha hb).comp (show Continuous (fun z : ℂ => (x,z)) from
    continuous_const.prodMk continuous_id)
  change Continuous (kernel a x) at hk
  obtain ⟨U, hU, K, hK, hs⟩ := uniform_support hz x
  have h0 (z) (hz : z ∉ K) : kernel a x z = 0 := hs x z (mem_of_mem_nhds hU) hz
  have hcomp : HasCompactSupport (kernel a x) :=
    .of_support_subset_isCompact hK (fun z hz => Classical.byContradiction fun hn => hz (h0 z hn))
  let f (z : ℂ) := (kernel a x z).re
  have hn : 0 ≤ f := by
    intro z
    change 0 ≤ (kernel a x z).re
    rw [kernel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases h : a (z⁻¹ • x) = 0
    · simp [h]
    have h' := hr z⁻¹ h
    rw [← one_div, Complex.div_re] at h'
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, zero_div, add_zero] at h'
    apply mul_nonneg _ (hb _).1
    exact le_of_not_gt (fun hneg => h'.not_ge
      (div_nonpos_of_nonpos_of_nonneg hneg.le (Complex.normSq_nonneg _)))
  have hcmp : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro z h
    by_contra hz
    exact h (by simp [f, h0 z hz])
  have pos : 0 < ∫ z, f z :=
    (show Continuous f from Complex.continuous_re.comp hk).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hcmp hn (x := 1) (by simp [f, kernel, hx])
  have he : (∫ z, f z) = (moment a x).re :=
    Complex.reCLM.integral_comp_comm (hk.integrable_of_hasCompactSupport hcomp)
  intro h
  simp [he, h] at pos

end URec
