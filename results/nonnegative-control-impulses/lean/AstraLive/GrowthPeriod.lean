import AstraLive.GrowthBase

noncomputable section
namespace NonnegativeControl.GrowthPeriod
open MeasureTheory Set

def slide (P s : ℝ) := if s < P then s else s-P

lemma slide_meas (P : ℝ) : Measurable (slide P) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.sub measurable_const)

lemma slide_split (P : ℝ) (μ : Measure ℝ) :
    μ.map (slide P) = μ.restrict (Iio P) +
      (μ.restrict (Ici P)).map (fun s => s-P) := by
  have h₁ : (μ.restrict (Iio P)).map (slide P) = μ.restrict (Iio P) := by
    have h : slide P =ᵐ[μ.restrict (Iio P)] id :=
      (ae_restrict_mem measurableSet_Iio).mono fun s hs => ite_eq_left hs
    exact (Measure.map_congr h).trans Measure.map_id
  have h₂ : (μ.restrict (Ici P)).map (slide P) =
      (μ.restrict (Ici P)).map (fun s => s-P) := by
    apply Measure.map_congr
    exact (ae_restrict_mem measurableSet_Ici).mono fun s hs => ite_eq_right (not_lt.mpr hs)
  have he : μ.restrict (Iio P) + μ.restrict (Ici P) = μ := by
    rw [← compl_Iio, Measure.restrict_add_restrict_compl measurableSet_Iio]
  calc
    _ = (μ.restrict (Iio P) + μ.restrict (Ici P)).map (slide P) := congrArg _ he.symm
    _ = _ := by rw [Measure.map_add _ _ (slide_meas P), h₁, h₂]

lemma translated_density (P S : ℝ) (q : ℝ → ENNReal) (hq : Measurable q) :
    ((volume.restrict (Icc P S)).withDensity q).map (fun t => t-P) =
      (volume.restrict (Icc 0 (S-P))).withDensity (fun t => q (t+P)) := by
  have hm : MeasurePreserving (fun t => t-P) (volume.restrict (Icc P S))
      (volume.restrict (Icc 0 (S-P))) := by
    have he : (fun t => t-P) ⁻¹' Icc 0 (S-P) = Icc P S := by
      ext t
      simp only [mem_preimage, mem_Icc, sub_nonneg, sub_le_sub_iff_right]
    exact he ▸ (measurePreserving_sub_right volume P).restrict_preimage
      (measurableSet_Icc (a := 0) (b := S-P))
  have hh : Measurable (fun t => q (t+P)) :=
    hq.comp (measurable_id.add_const _)
  ext E hE
  rw [Measure.map_apply hm.measurable hE, withDensity_apply _ (hm.measurable hE),
    withDensity_apply _ hE, ← hm.map_eq, setLIntegral_map hE hh hm.measurable]
  simp only [sub_add_cancel]

lemma regular_slide {μ : Measure ℝ} {P S : ℝ} (hp : 0 < P) (hs : 2*P ≤ S)
    (hμ : regularInput S μ) : regularInput (S-P) (μ.map (slide P)) := by
  obtain ⟨g,hg,⟨M,hM⟩,rfl⟩ := hμ
  let q (t : ℝ) := ENNReal.ofReal (g t)
  have hq : Measurable q := hg.ennreal_ofReal
  have hleft : Iio P ∩ Icc 0 S = Iio P ∩ Icc 0 (S-P) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc]
    constructor <;> rintro ⟨hx,hx',_⟩ <;> exact ⟨hx,hx',by linarith⟩
  have hright : Ici P ∩ Icc 0 S = Icc P S := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hp.le.trans h.1,h.2⟩⟩
  refine ⟨fun s => (Iio P).indicator g s + g (s+P),
    (hg.indicator measurableSet_Iio).add (hg.comp (measurable_id.add_const P)), ⟨2*M,?_⟩, ?_⟩
  · intro s
    dsimp only
    have hM0 := (hM 0).1.trans (hM 0).2
    by_cases h : s ∈ Iio P
    · rw [indicator_of_mem h]
      exact ⟨add_nonneg (hM s).1 (hM _).1, by linarith [(hM s).2,(hM (s+P)).2]⟩
    · rw [indicator_of_notMem h, zero_add]
      exact ⟨(hM _).1, by linarith [(hM (s+P)).2]⟩
  · have he : (fun s => ENNReal.ofReal ((Iio P).indicator g s + g (s+P))) =
        (Iio P).indicator q + (fun t => q (t+P)) := by
      funext s
      rw [Pi.add_apply]
      by_cases h : s ∈ Iio P
      · rw [indicator_of_mem h, indicator_of_mem h]
        exact ENNReal.ofReal_add (hM s).1 (hM _).1
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_add, zero_add]
    rw [slide_split, restrict_withDensity measurableSet_Iio, restrict_withDensity measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Ici,
      hleft, hright, translated_density P S q hq, he,
      withDensity_add_left (hq.indicator measurableSet_Iio), withDensity_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]

lemma slide_reaches {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ}
    {P S : ℝ} (hp : 0 < P) (he : eflow A P = 1) (hs : 2*P ≤ S)
    {μ : Measure ℝ} (hm : reaches A B x y S μ) :
    reaches A B x y (S-P) (μ.map (slide P)) := by
  obtain ⟨_,hfin,hsupp,hreach⟩ := hm
  have eq (s : ℝ) : eflow A (s-P) = eflow A s := by
    calc
      _ = eflow A (s-P) * eflow A P := by rw [he, mul_one]
      _ = _ := by rw [← eflow_add, sub_add_cancel]
  refine ⟨by linarith, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply (slide_meas P) measurableSet_Icc.compl]
    apply measure_mono_null _ hsupp
    intro t ht
    change slide P t ∉ Icc 0 (S-P) at ht
    rintro ⟨ht0,htS⟩
    apply ht
    rw [slide]
    split
    · exact ⟨ht0,by linarith⟩
    · constructor <;> linarith
  · intro i
    have hc : Continuous (fun s => ray A B s i) :=
      (continuous_apply i).comp
        (continuousOn_univ.mp (OscMatrix.flow_analytic A B).continuousOn)
    rw [eq, integral_map (slide_meas P).aemeasurable hc.aestronglyMeasurable, hreach i]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro t
    change ray A B t i = ray A B (slide P t) i
    simp only [ray, slide]
    split
    · rfl
    · rw [eq]

end NonnegativeControl.GrowthPeriod
namespace NonnegativeControl
open GrowthPeriod

theorem growth_period {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ}
    {P T : ℝ} (hp : 0 < P) (he : eflow A P = 1)
    (hm : ∃ μ, reaches A B x y T μ)
    (hi : IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ} T ∨
      IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ ∧ regularInput S μ} T) :
    T ≤ 2*P := by
  by_contra! ht
  rcases hi with h | h
  · obtain ⟨μ,hμ⟩ := hm
    have hs : T ≤ T-P := h.1 ⟨_, slide_reaches hp he ht.le hμ⟩
    linarith
  · obtain ⟨S,⟨μ,hμ,hreg⟩,hlo,hhi⟩ := h.exists_between (lt_add_of_pos_right T hp)
    have hs := ht.le.trans hlo
    have hl : T ≤ S-P := h.1 ⟨_, slide_reaches hp he hs hμ, regular_slide hp hs hreg⟩
    linarith

end NonnegativeControl
