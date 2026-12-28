import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace NonnegativeControl
open MeasureTheory Set Filter Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

namespace OscCone

/-- Strict dual inequalities put a point in a convex cone, whether closed or not. -/
private lemma mem_cone {D : Set V} (h0 : 0 ∈ D) (hc : Convex ℝ D)
    (hsm : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ D, c • x ∈ D) (z : V)
    (h : ∀ p : V →L[ℝ] ℝ, p ≠ 0 → (∀ x ∈ D, p x ≤ 0) → p z < 0) : z ∈ D := by
  have hi : (interior D).Nonempty := by
    rw [hc.interior_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, h0⟩]
    by_contra he
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr he)
    let p := f.toContinuousLinearMap
    have hp : p ≠ 0 := fun hp => hf (LinearMap.toContinuousLinearMap.injective
      (hp.trans (map_zero LinearMap.toContinuousLinearMap).symm))
    have hz (x : V) (hx : x ∈ D) : p x = 0 := by
      change f x = 0
      apply LinearMap.mem_ker.mp
      apply hker
      simpa using vsub_mem_vectorSpan ℝ hx h0
    have h1 := h p hp (fun x hx => (hz x hx).le)
    have h2 := h (-p) (neg_ne_zero.mpr hp) (fun x hx => by simp [hz x hx])
    exact (neg_nonneg.mpr h1.le).not_gt h2
  by_contra hn
  obtain ⟨p, hp, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point hc
    (fun hm => hn (interior_subset hm)) hi
  have hpz : 0 ≤ p z := by simpa using hle 0 h0
  apply hpz.not_gt
  refine h p hp fun x hx => ?_
  by_contra! hpos
  have ht := hle _ (hsm ((p z + 1) / p x) (by positivity) x hx)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at ht
  exact (lt_add_one _).not_ge ht

private def densities (curve : ℝ → V) (S : ℝ) : Set V :=
  {z | ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, 0 ≤ g t) ∧
    z = ∫ t in Icc 0 S, g t • curve t}

omit [FiniteDimensional ℝ V] in
private lemma density_zero (curve : ℝ → V) (S : ℝ) : 0 ∈ densities curve S := by
  exact ⟨fun _ => 0, continuous_const, fun _ => le_rfl, by simp⟩

omit [FiniteDimensional ℝ V] in
private lemma density_smul (curve : ℝ → V) (S : ℝ) (c : ℝ) (hc : 0 ≤ c)
    (x : V) (hx : x ∈ densities curve S) : c • x ∈ densities curve S := by
  obtain ⟨g, hg, hn, rfl⟩ := hx
  refine ⟨fun t => c * g t, continuous_const.mul hg, fun t => mul_nonneg hc (hn t), ?_⟩
  simp only [mul_smul, integral_smul]

omit [FiniteDimensional ℝ V] in
private lemma density_convex {curve : ℝ → V} (hc : Continuous curve) (S : ℝ) :
    Convex ℝ (densities curve S) := by
  intro x hx y hy c d hc' hd _
  obtain ⟨g, hg, hn, hg'⟩ := density_smul curve S c hc' x hx
  obtain ⟨f, hf, hm, hf'⟩ := density_smul curve S d hd y hy
  refine ⟨fun t => g t + f t, hg.add hf, fun t => add_nonneg (hn t) (hm t), ?_⟩
  rw [hg', hf']
  simp only [add_smul]
  exact (integral_add (hg.smul hc).integrableOn_Icc (hf.smul hc).integrableOn_Icc).symm

private lemma vanishes_on_interval {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ s ∈ Icc 0 r, 0 ≤ f s) (hi : (∫ s in Icc 0 r, f s) ≤ 0) :
    ∀ s ∈ Icc 0 r, f s = 0 := by
  have he : (∫ s in Icc 0 r, f s) = 0 := le_antisymm hi (setIntegral_nonneg measurableSet_Icc hn)
  have hn' : 0 ≤ᵐ[volume.restrict (Icc 0 r)] f :=
    (ae_restrict_mem measurableSet_Icc).mono hn
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn' hf.integrableOn_Icc).mp he
  have hsub : Icc 0 r ⊆ closure (interior (Icc 0 r)) := by
    rw [interior_Icc, closure_Ioo hr.ne]
  have hh := Measure.eqOn_of_ae_eq ha hf.continuousOn continuousOn_const hsub
  exact fun _ hs => hh hs

/-- The positive part of a tested curve detects a violation even at an endpoint. -/
private lemma density_sign {curve : ℝ → V} (hc : Continuous curve) {S : ℝ} (hs : 0 < S)
    (p : V →L[ℝ] ℝ) (hle : ∀ x ∈ densities curve S, p x ≤ 0) :
    ∀ t ∈ Icc 0 S, p (curve t) ≤ 0 := by
  let := FiniteDimensional.completeSpace ℝ V
  let g := fun t => max (p (curve t)) 0
  have hg : Continuous g := (p.continuous.comp hc).max continuous_const
  have hm := hle (∫ t in Icc 0 S, g t • curve t)
    ⟨g, hg, fun t => le_max_right _ _, rfl⟩
  rw [← p.integral_comp_comm (φ := fun t => g t • curve t) (hg.smul hc).integrableOn_Icc] at hm
  have hn (t : ℝ) (_ : t ∈ Icc 0 S) : 0 ≤ p (g t • curve t) := by
    rw [map_smul, smul_eq_mul]
    rcases le_total (p (curve t)) 0 with h | h
    · simp [g, max_eq_right h]
    · exact mul_nonneg (le_max_right _ _) h
  have hz := vanishes_on_interval hs (p.continuous.comp (hg.smul hc)) hn hm
  intro t ht
  by_contra! h
  have hh : p (g t • curve t) = 0 := hz t ht
  rw [map_smul, smul_eq_mul] at hh
  exact (mul_pos (h.trans_le (le_max_left _ _)) h).ne' hh

private lemma unit_separator {curve : ℝ → V} (hc : Continuous curve) {S : ℝ} (hs : 0 < S)
    {x : V} (hx : x ∉ densities curve S) :
    ∃ p : V →L[ℝ] ℝ, ‖p‖ = 1 ∧ p x ≤ 0 ∧ ∀ t ∈ Icc 0 S, 0 ≤ p (curve t) := by
  have hex : ∃ q : V →L[ℝ] ℝ, q ≠ 0 ∧ (∀ y ∈ densities curve S, q y ≤ 0) ∧ 0 ≤ q x := by
    by_contra! h
    exact hx (mem_cone (density_zero curve S) (density_convex hc S) (density_smul curve S) x h)
  obtain ⟨q, hq, hle, hqx⟩ := hex
  have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hp := (inv_pos.mpr hn).le
  refine ⟨‖q‖⁻¹ • (-q), ?_, ?_, fun t ht => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hp, norm_neg, inv_mul_cancel₀ hn.ne']
  · change ‖q‖⁻¹ * (-q x) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr hqx)
  · change 0 ≤ ‖q‖⁻¹ * (-q (curve t))
    exact mul_nonneg hp (neg_nonneg.mpr (density_sign hc hs q hle t ht))

end OscCone

open OscCone in
theorem boundary (curve z : ℝ → V) (hc : Continuous curve) (hz : Continuous z)
    {T : ℝ} (ht : 0 < T)
    (h : ∀ S : ℝ, 0 < S → S < T → ∀ g : ℝ → ℝ, Continuous g → (∀ s, 0 ≤ g s) →
      z S ≠ ∫ s in Set.Icc 0 S, g s • curve s) :
    ∃ p : V →L[ℝ] ℝ, p ≠ 0 ∧ p (z T) ≤ 0 ∧ ∀ s ∈ Set.Icc 0 T, 0 ≤ p (curve s) := by
  have hcT : T ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo ht.ne]
    exact ⟨ht.le, le_rfl⟩
  obtain ⟨S, hS, hST⟩ := mem_closure_iff_seq_limit.mp hcT
  have hbad (n : ℕ) : z (S n) ∉ densities curve (S n) := by
    rintro ⟨g, hg, hn, he⟩
    exact h _ (hS n).1 (hS n).2 g hg hn he
  choose P hnorm hle hge using fun n => unit_separator hc (hS n).1 (hbad n)
  let := FiniteDimensional.proper ℝ (V →L[ℝ] ℝ)
  have hsph (n : ℕ) : P n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hnorm]
  obtain ⟨p, hp, φ, hφ, hP⟩ := (isCompact_sphere _ _).tendsto_subseq hsph
  rw [Metric.mem_sphere, dist_zero_right] at hp
  have hSφ := hST.comp hφ.tendsto_atTop
  have hev : Continuous (fun t : (V →L[ℝ] ℝ) × V => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨p, norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero), ?_, ?_⟩
  · have hzφ := (hz.tendsto T).comp hSφ
    exact le_of_tendsto' ((hev.tendsto _).comp (hP.prodMk_nhds hzφ)) (fun n => hle (φ n))
  · have hsub : Ioo 0 T ⊆ {s | 0 ≤ p (curve s)} := by
      intro s hs
      have hlim : Tendsto (fun n => P (φ n) (curve s)) atTop (𝓝 (p (curve s))) :=
        (hev.tendsto _).comp (hP.prodMk_nhds tendsto_const_nhds)
      exact ge_of_tendsto hlim ((hSφ.eventually_const_lt hs.2).mono fun n hn =>
        hge (φ n) s ⟨hs.1.le, hn.le⟩)
    have hall := closure_minimal hsub (isClosed_le continuous_const (p.continuous.comp hc))
    rw [closure_Ioo ht.ne] at hall
    exact fun s hs => hall hs

theorem smooth_measure {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (curve : ℝ → V) (_hc : Continuous curve)
    (S : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hn : ∀ s, 0 ≤ g s) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 ∧
      (∃ h : ℝ → ℝ, Measurable h ∧ (∃ M : ℝ, ∀ s, 0 ≤ h s ∧ h s ≤ M) ∧
        μ = (volume.restrict (Set.Icc 0 S)).withDensity (fun s => ENNReal.ofReal (h s))) ∧
      (∫ s in Set.Icc 0 S, g s • curve s) = ∫ s, curve s ∂μ := by
  let f := (Icc 0 S).indicator g
  have hm : Measurable f := hg.measurable.indicator measurableSet_Icc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).bddAbove_image hg.continuousOn
  have hb (s : ℝ) : 0 ≤ f s ∧ f s ≤ max M 0 := by
    unfold f
    by_cases hs : s ∈ Icc 0 S
    · rw [indicator_of_mem hs]
      exact ⟨hn s, (hM (mem_image_of_mem g hs)).trans (le_max_left _ _)⟩
    · rw [indicator_of_notMem hs]
      exact ⟨le_rfl, le_max_right _ _⟩
  refine ⟨(volume.restrict (Icc 0 S)).withDensity (fun s => ENNReal.ofReal (f s)), ?_, ?_,
    ⟨f, hm, ⟨max M 0, hb⟩, rfl⟩, ?_⟩
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal (max M 0))
      (fun s => ENNReal.ofReal_le_ofReal (hb s).2)) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  · apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  · rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    simp only [f, indicator_of_mem hs, ENNReal.toReal_ofReal (hn s)]

end NonnegativeControl
