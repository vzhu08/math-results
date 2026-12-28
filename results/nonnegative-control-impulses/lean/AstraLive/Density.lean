import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Composition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace NonnegativeControl
open MeasureTheory Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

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

private lemma wait_strict {curve : ℝ → V} (hA : AnalyticOnNhd ℝ curve univ)
    (hspan : ∀ p : V →L[ℝ] ℝ, (∀ s, p (curve s) = 0) → p = 0)
    {r : ℝ} (hr : 0 < r) (p : V →L[ℝ] ℝ) (hp : p ≠ 0)
    (hn : ∀ s ∈ Icc 0 r, p (curve s) ≤ 0) : p (∫ s in Icc 0 r, curve s) < 0 := by
  let := FiniteDimensional.completeSpace ℝ V
  have hc : Continuous curve := continuousOn_univ.mp hA.continuousOn
  rw [← p.integral_comp_comm hc.integrableOn_Icc]
  by_contra! hi
  have he : (∫ s in Icc 0 r, -p (curve s)) ≤ 0 := by
    rw [integral_neg]
    exact neg_nonpos.mpr hi
  have hz := vanishes_on_interval hr (p.continuous.comp hc).neg
    (fun s hs => neg_nonneg.mpr (hn s hs)) he
  have han : AnalyticOnNhd ℝ (p ∘ curve) univ := fun s hs =>
    (p.analyticAt (curve s)).comp (hA s hs)
  have hloc : (p ∘ curve) =ᶠ[nhds (r/2)] (fun _ => 0) := by
    exact Filter.Eventually.mono (Icc_mem_nhds (half_pos hr) (half_lt_self hr)) fun s hs =>
      neg_eq_zero.mp (hz s hs)
  have hall := han.eq_of_eventuallyEq analyticOnNhd_const hloc
  exact hp (hspan p (fun s => congrFun hall s))

theorem smooth_atoms (curve : ℝ → V) (hA : AnalyticOnNhd ℝ curve Set.univ)
    (hspan : ∀ p : V →L[ℝ] ℝ, (∀ s, p (curve s) = 0) → p = 0)
    {r S : ℝ} (hr : 0 < r) (hrs : r ≤ S) {ι : Type} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc 0 S) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
      (∫ s in Set.Icc 0 r, curve s) + (∑ i, w i • curve (a i)) =
        ∫ s, curve s ∂((volume.restrict (Set.Icc 0 S)).withDensity
          (fun s => ENNReal.ofReal (g s))) := by
  have hc : Continuous curve := continuousOn_univ.mp hA.continuousOn
  have hmem : (∫ s in Icc 0 r, curve s) + (∑ i, w i • curve (a i)) ∈ densities curve S := by
    refine mem_cone (density_zero curve S) (density_convex hc S) (density_smul curve S) _
      fun p hp hle => ?_
    have hn := density_sign hc (hr.trans_le hrs) p hle
    rw [map_add, map_sum]
    refine add_neg_of_neg_of_nonpos
      (wait_strict hA hspan hr p hp (fun s hs => hn s ⟨hs.1, hs.2.trans hrs⟩)) ?_
    refine Finset.sum_nonpos fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (hn _ (ha i))
  obtain ⟨g, hg, hn, he⟩ := hmem
  have hm := hg.measurable.indicator (measurableSet_Icc (a := (0:ℝ)) (b := S))
  refine ⟨(Icc 0 S).indicator g, hm, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).bddAbove_image hg.continuousOn
    refine ⟨max M 0, fun s => ?_⟩
    by_cases hs : s ∈ Icc 0 S
    · rw [indicator_of_mem hs]
      exact ⟨hn s, (hM (mem_image_of_mem g hs)).trans (le_max_left _ _)⟩
    · rw [indicator_of_notMem hs]
      exact ⟨le_rfl, le_max_right _ _⟩
  · rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), he]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_)
    simp only [indicator_of_mem hs, ENNReal.toReal_ofReal (hn s)]

end NonnegativeControl
