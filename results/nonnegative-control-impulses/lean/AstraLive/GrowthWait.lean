import AstraLive.GrowthBase
import AstraLive.OscCone
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open MeasureTheory Set Filter Topology
namespace NonnegativeControl
namespace WaitAux
open OscMatrix
variable {n : ℕ}

open scoped Matrix.Norms.Operator

private theorem zero (A : Sq n ℝ) (x : Fin n → ℝ) : ray A x 0 = x := by
  rw [ray, flow_exp, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

private theorem ray_cont (A : Sq n ℝ) (x : Fin n → ℝ) : Continuous (ray A x) :=
  continuousOn_univ.mp (flow_analytic A x).continuousOn

private theorem extend_input {S r : ℝ} (hr : r ≤ S) {μ : Measure ℝ}
    (h : regularInput r μ) : regularInput S μ := by
  obtain ⟨g, hg, ⟨M,hM⟩, rfl⟩ := h
  refine ⟨(Icc 0 r).indicator g, hg.indicator measurableSet_Icc, ⟨M, ?_⟩, ?_⟩
  · intro t
    by_cases ht : t ∈ Icc 0 r
    · rw [indicator_of_mem ht]
      exact hM t
    · rw [indicator_of_notMem ht]
      exact ⟨le_rfl, (hM t).1.trans (hM t).2⟩
  · have he : (fun s => ENNReal.ofReal ((Icc 0 r).indicator g s)) =
        (Icc 0 r).indicator (fun s => ENNReal.ofReal (g s)) := by
      funext s
      by_cases h : s ∈ Icc 0 r <;> simp [Set.indicator, h]
    rw [he, withDensity_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hr)]

private theorem realize {A : Sq n ℝ} {B x y : Fin n → ℝ} {S : ℝ} (hs : 0 < S)
    (h : ∀ p, admissible A B S p → 0 < p (y - ray A x S)) :
    ∃ μ, reaches A B x y S μ ∧ regularInput S μ := by
  let z := y - ray A x S
  have hc := ray_cont A B
  have hex : ∃ r : ℝ, 0 < r ∧ r < S ∧ ∃ g : ℝ → ℝ, Continuous g ∧ (∀ s, 0 ≤ g s) ∧
      z = ∫ s in Icc 0 r, g s • ray A B s := by
    by_contra hn
    obtain ⟨p, hp, hz, hp'⟩ := boundary (ray A B) (fun _ => z) hc continuous_const hs
      (fun r hr hrS g hg hn' he => hn ⟨r, hr, hrS, g, hg, hn', he⟩)
    exact hz.not_gt (h p ⟨hp,hp'⟩)
  obtain ⟨r, _, hr, g, hg, hn, he⟩ := hex
  obtain ⟨μ, hfin, hsup, hreg, hμ⟩ := smooth_measure (ray A B) hc r g hg hn
  have hi : Integrable (ray A B) μ := by
    have hmem : ∀ᵐ s ∂μ, s ∈ Icc 0 r := ae_iff.mpr hsup
    have hir : Integrable (ray A B) (μ.restrict (Icc 0 r)) := hc.integrableOn_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hir
  refine ⟨μ, ⟨hs.le, hfin, measure_mono_null (compl_subset_compl.mpr
    (Icc_subset_Icc_right hr.le)) hsup, ?_⟩, extend_input hr.le hreg⟩
  intro i
  have hpi : (∫ s, ray A B s ∂μ) i = ∫ s, ray A B s i ∂μ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hi).symm
  have hy : y = ray A x S + ∫ s, ray A B s ∂μ :=
    (sub_eq_iff_eq_add'.mp (he.trans hμ))
  rw [← hpi]
  exact congrFun hy i

private theorem still_strict {A : Sq n ℝ} {B x : Fin n → ℝ} {T : ℝ}
    (h : ∀ p, admissible A B T p → 0 < p x) :
    ∀ᶠ y in 𝓝 x, ∀ p, admissible A B T p → 0 < p y := by
  let V := Fin n → ℝ
  let P := V →L[ℝ] ℝ
  let K : Set P := Metric.sphere 0 1 ∩ {p | ∀ s ∈ Icc 0 T, 0 ≤ p (ray A B s)}
  have hk : IsCompact K := by
    let := FiniteDimensional.proper ℝ P
    apply (isCompact_sphere _ _).inter_right
    simp only [ofPred_forall]
    refine isClosed_iInter fun s => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (continuous_id.clm_apply continuous_const)
  have hopen : IsOpen {t : V × P | 0 < t.2 t.1} :=
    isOpen_lt continuous_const (continuous_snd.clm_apply continuous_fst)
  have hsub : {x} ×ˢ K ⊆ {t : V × P | 0 < t.2 t.1} := by
    rintro ⟨y,p⟩ ⟨hy, hnorm, hnonneg⟩
    obtain rfl : y = x := hy
    rw [Metric.mem_sphere, dist_zero_right] at hnorm
    exact h p ⟨norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero), hnonneg⟩
  obtain ⟨U, W, hu, _, hx, hw, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hk hopen hsub
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with y hy
  intro p hp
  have hn := norm_pos_iff.mpr hp.1
  have hq : ‖p‖⁻¹ • p ∈ K := by
    constructor
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    · exact fun s hs => mul_nonneg (inv_nonneg.mpr hn.le) (hp.2 s hs)
  have hpos : 0 < ‖p‖⁻¹ * p y := huv (show (y, ‖p‖⁻¹ • p) ∈ U ×ˢ W from ⟨hy, hw hq⟩)
  exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hn.le)

theorem wait_positive {A : Sq n ℝ} {B y : Fin n → ℝ}
    (hn : 0 < n) (hb : cyclicCol A B) (hy : A.mulVec y + B = 0)
    {h : ℝ} (hh : 0 < h) {p : (Fin n → ℝ) →L[ℝ] ℝ}
    (hp : admissible A B h p) : 0 < p (y - ray A y h) := by
  let g := fun s => p (ray A y s)
  have hder (s) : HasDerivAt g (-p (ray A B s)) s := by
    have hd := p.hasFDerivAt.comp_hasDerivAt s (flow_deriv A y s)
    rw [eq_neg_of_add_eq_zero_left hy, Matrix.mulVec_neg, map_neg] at hd
    exact hd
  have hd : Differentiable ℝ g := fun s => (hder s).differentiableAt
  have anti : AntitoneOn g (Icc 0 h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn
    intro s hs
    rw [(hder s).deriv]
    exact neg_nonpos.mpr (hp.2 s (interior_subset hs))
  have hstrict : g h < g 0 := by
    by_contra! hle
    have he : g =ᶠ[𝓝 (h/2)] fun _ => g 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith : 0 < h/2) (by linarith : h/2 < h)] with s hs
      have hs' := Ioo_subset_Icc_self hs
      exact le_antisymm (anti (left_mem_Icc.mpr hh.le) hs' hs.1.le)
        (hle.trans (anti hs' (right_mem_Icc.mpr hh.le) hs.2.le))
    have ha : AnalyticOnNhd ℝ g univ := fun t ht =>
      (p.analyticAt _).comp (flow_analytic A y t ht)
    have hg := ha.eq_of_eventuallyEq analyticOnNhd_const he
    apply hp.1
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    apply flow_separate A B hb
    intro s
    have h0 : HasDerivAt g 0 s := by
      rw [hg]
      exact hasDerivAt_const _ _
    exact neg_eq_zero.mp ((hder s).unique h0)
  rw [map_sub, sub_pos]
  simpa only [g, zero] using hstrict

private theorem residual (A : Sq n ℝ) (B x y : Fin n → ℝ) (D : Finset ℝ) {T : ℝ}
    (he : y = ray A x T + ∑ s ∈ D, ray A B s) (h : ℝ) :
    y - ray A x (T+h) = (y - ray A y h) + ∑ s ∈ D, ray A B (h+s) := by
  have he' : ray A y h = ray A x (T+h) + ∑ s ∈ D, ray A B (h+s) := by
    rw [he, add_comm T h]
    unfold ray
    rw [Matrix.mulVec_add, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_mulVec, eflow_add]
  rw [he']
  abel

private theorem adj_strict {A : Sq n ℝ} {B y : Fin n → ℝ} {T c : ℝ}
    (hy : ∀ p, admissible A B T p → 0 < p (c • B - A.mulVec y)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ p, admissible A B T p →
      0 < p (c • ray A B h - h⁻¹ • (ray A y h - y)) := by
  have hs : Tendsto (fun h : ℝ => h⁻¹ • (ray A y h - y)) (𝓝[>] 0) (𝓝 (A.mulVec y)) := by
    have hd : HasDerivAt (ray A y) (A.mulVec y) 0 := by
      have he : HasDerivAt (ray A y) (ray A (A.mulVec y) 0) 0 := flow_deriv A y 0
      rwa [zero] at he
    simpa only [zero_add, zero] using hd.tendsto_slope_zero_right
  have hl : Tendsto (ray A B) (𝓝[>] 0) (𝓝 B) := by
    simpa only [zero] using ((ray_cont A B).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ((tendsto_const_nhds.smul hl).sub hs).eventually (still_strict hy)

end WaitAux
open WaitAux

theorem growth_later {n : ℕ} (hn : 0<n) (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ)
    (hb : cyclicCol A B) {T : ℝ} (ht : 0<T) (D : Finset ℝ)
    (hd : ∀ s ∈ D, s ∈ Set.Icc 0 T) (h0 : (0:ℝ) ∈ D)
    (x y : Fin n → ℝ) (he : y = ray A x T + ∑ s ∈ D, ray A B s)
    (hy : A.mulVec y + B = 0 ∨ ∃ c : ℝ, ∀ q : (Fin n → ℝ) →L[ℝ] ℝ,
      admissible A B T q → 0 < q (c • B - A.mulVec y)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ μ, reaches A B x y (T+h) μ ∧ regularInput (T+h) μ := by
  have shifted {h : ℝ} (hh : 0 < h) {p} (hp : admissible A B (T+h) p)
      (s : ℝ) (hs : s ∈ D) : 0 ≤ p (ray A B (h+s)) := by
    obtain ⟨hs₁, hs₂⟩ := hd s hs
    exact hp.2 _ ⟨by linarith, by linarith⟩
  rcases hy with hy | ⟨c, hy⟩
  · filter_upwards [eventually_mem_nhdsWithin] with h hh
    change 0 < h at hh
    apply realize (add_pos ht hh)
    intro p hp
    rw [residual A B x y D he h, map_add, map_sum]
    have hp' : admissible A B h p :=
      ⟨hp.1, fun s hs => hp.2 s (Icc_subset_Icc_right (by linarith : h ≤ T+h) hs)⟩
    exact add_pos_of_pos_of_nonneg (wait_positive hn hb hy hh hp')
      (Finset.sum_nonneg (shifted hh hp))
  · have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, h*c < 1 := by
      have hc : Continuous (fun h : ℝ => h*c) := by fun_prop
      exact (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simp))
    filter_upwards [eventually_mem_nhdsWithin, adj_strict hy, hs] with h hh hpos hsmall
    change 0 < h at hh
    apply realize (add_pos ht hh)
    intro p hp
    rw [residual A B x y D he h, map_add, map_sum, ← Finset.add_sum_erase _ _ h0, add_zero]
    have hrest := Finset.sum_nonneg (s := D.erase 0)
      (fun s hs => shifted hh hp s (Finset.mem_of_mem_erase hs))
    have hB := shifted hh hp 0 h0
    rw [add_zero] at hB
    have hrem := mul_nonneg (sub_nonneg.mpr hsmall.le) hB
    have hp' : admissible A B T p :=
      ⟨hp.1, fun s hs => hp.2 s (Icc_subset_Icc_right (by linarith : T ≤ T+h) hs)⟩
    have hu := mul_pos hh (hpos p hp')
    rw [map_sub, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul,
      mul_sub, ← mul_assoc h h⁻¹, mul_inv_cancel₀ hh.ne', one_mul] at hu
    rw [map_sub]
    linarith

end NonnegativeControl
