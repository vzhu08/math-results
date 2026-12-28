import AstraLive.GrowthBase
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace NonnegativeControl
open MeasureTheory Filter Set Topology OscMatrix
open scoped Matrix.Norms.Operator

variable {n : ℕ}

namespace GrowthDirection

private abbrev V (n : ℕ) := Fin n → ℝ

private def strictSet (A : Sq n ℝ) (B : V n) (T : ℝ) : Set (V n) :=
  {v | ∀ q : V n →L[ℝ] ℝ, admissible A B T q → 0 < q v}

/-- The orbit integral pairs strictly positively with each admissible functional. -/
private lemma strict_integral (hn : 0 < n) (A : Sq n ℝ) (B : V n)
    (hb : cyclicCol A B) {T : ℝ} (ht : 0 < T) :
    (∫ s in Icc 0 T, ray A B s) ∈ strictSet A B T := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro q hq
  have han : AnalyticOnNhd ℝ (q ∘ ray A B) univ :=
    fun t hs => (q.analyticAt _).comp (flow_analytic A B t hs)
  have hc : Continuous (ray A B) := continuousOn_univ.mp (flow_analytic A B).continuousOn
  rw [← q.integral_comp_comm hc.integrableOn_Icc]
  have hn' : 0 ≤ᵐ[volume.restrict (Icc 0 T)] q ∘ ray A B :=
    (ae_restrict_mem measurableSet_Icc).mono hq.2
  have hf := q.continuous.comp hc
  by_contra! hle
  have he := (integral_eq_zero_iff_of_nonneg_ae hn' hf.integrableOn_Icc).mp
    (le_antisymm hle (integral_nonneg_of_ae hn'))
  have hsub : Icc 0 T ⊆ closure (interior (Icc 0 T)) := by
    rw [interior_Icc, closure_Ioo ht.ne]
  have heq := Measure.eqOn_of_ae_eq he hf.continuousOn continuousOn_const hsub
  have hloc : (q ∘ ray A B) =ᶠ[𝓝 (T/2)] (fun _ => 0) :=
    Eventually.mono (Icc_mem_nhds (half_pos ht) (half_lt_self ht)) fun _ h => heq h
  have hz := han.eq_of_eventuallyEq analyticOnNhd_const hloc
  exact hq.1 (flow_separate A B hb q fun s => congrFun hz s)

/-- It is enough to test on the compact set of admissible functionals of norm one. -/
private lemma strict_open (A : Sq n ℝ) (B : V n) (T : ℝ) : IsOpen (strictSet A B T) := by
  let := FiniteDimensional.proper ℝ (V n →L[ℝ] ℝ)
  let D := {q : V n →L[ℝ] ℝ | ‖q‖ = 1 ∧ ∀ s ∈ Icc 0 T, 0 ≤ q (ray A B s)}
  have hD : IsCompact D := by
    have hneg : IsClosed {q : V n →L[ℝ] ℝ | ∀ s ∈ Icc 0 T, 0 ≤ q (ray A B s)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.clm_apply continuous_const)
    have hdisk : IsCompact {q : V n →L[ℝ] ℝ | ‖q‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : V n →L[ℝ] ℝ) 1
    exact hdisk.inter_right hneg
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hop : IsOpen {a : (V n →L[ℝ] ℝ) × V n | 0 < a.1 a.2} :=
    isOpen_lt continuous_const (continuous_fst.clm_apply continuous_snd)
  have hsub : D ×ˢ {x} ⊆ {a : (V n →L[ℝ] ℝ) × V n | 0 < a.1 a.2} := by
    rintro ⟨q, v⟩ ⟨hq, hv⟩
    change v = x at hv
    subst v
    exact hx q ⟨norm_ne_zero_iff.mp (hq.1.trans_ne one_ne_zero), hq.2⟩
  obtain ⟨U, W, -, ho, hU, hW, hcross⟩ := generalized_tube_lemma hD isCompact_singleton hop hsub
  refine mem_of_superset (ho.mem_nhds (hW (mem_singleton x))) ?_
  intro v hv q hq
  have hnorm := norm_pos_iff.mpr hq.1
  have hi := inv_pos.mpr hnorm
  have hu : ‖q‖⁻¹ • q ∈ D := by
    refine ⟨?_, fun s hs => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hi.le, inv_mul_cancel₀ hnorm.ne']
    · exact mul_nonneg hi.le (hq.2 s hs)
  have hpos : 0 < ‖q‖⁻¹ * q v := hcross (show (‖q‖⁻¹ • q, v) ∈ U ×ˢ W from ⟨hU hu, hv⟩)
  exact pos_of_mul_pos_right hpos hi.le

private lemma solve_direction [Nonempty (Fin n)] (A : Sq n ℝ) (B : V n) (hb : cyclicCol A B)
    (v : V n) : ∃ (c : ℝ) (y : V n), c • B - A.mulVec y = v := by
  unfold cyclicCol at hb
  have htop := hb.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi])
  have hv : v ∈ Submodule.span ℝ (range fun j : Fin n => (A ^ j.val).mulVec B) := by
    rw [htop]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    dsimp only
    cases j.val with
    | zero => exact ⟨1, 0, by simp⟩
    | succ k =>
      refine ⟨0, -((A^k).mulVec B), ?_⟩
      rw [zero_smul, Matrix.mulVec_neg, zero_sub, neg_neg, Matrix.mulVec_mulVec, pow_succ']
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c, u, rfl⟩ := ihx
    obtain ⟨d, w, rfl⟩ := ihy
    exact ⟨c+d, u+w, by rw [add_smul, Matrix.mulVec_add]; abel⟩
  | smul r x _ ih =>
    obtain ⟨c, u, rfl⟩ := ih
    exact ⟨r*c, r • u, by rw [mul_smul, Matrix.mulVec_smul, smul_sub]⟩

private def segment (y B : V n) (t : ℝ) := (1-t) • y + t • B

private def rows (A : Sq n ℝ) (y : V n) : Sq n ℝ :=
  Matrix.of fun j : Fin n => (A ^ j.val).mulVec y

private lemma det_analytic (A : Sq n ℝ) (y B : V n) :
    AnalyticOnNhd ℝ (fun t => (rows A (segment y B t)).det) univ := by
  have he (i j : Fin n) :
      AnalyticOnNhd ℝ (fun t => rows A (segment y B t) i j) univ := by
    simp only [rows, Matrix.of_apply, segment, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    intro t _
    exact ((analyticAt_const.fun_sub analyticAt_id).fun_mul analyticAt_const).fun_add
      (analyticAt_id.fun_mul analyticAt_const)
  simp only [Matrix.det_apply']
  apply Finset.analyticOnNhd_fun_sum
  intro σ _
  exact analyticOnNhd_const.mul
    (Finset.analyticOnNhd_fun_prod _ (fun i _ => he (σ i) i))

/-- The determinant does not vanish at the far end, so cyclic vectors approach the near end. -/
private lemma choose_cyclic (A : Sq n ℝ) (B : V n) (hb : cyclicCol A B) {T : ℝ}
    (c : ℝ) (y : V n) (hy : c • B - A.mulVec y ∈ strictSet A B T) :
    ∃ x : V n, cyclicCol A x ∧ c • B - A.mulVec x ∈ strictSet A B T := by
  have hcont : Continuous (fun t => c • B - A.mulVec (segment y B t)) := by
    have hg : Continuous (segment y B) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact continuous_const.sub (A.mulVecLin.toContinuousLinearMap.continuous.comp hg)
  have hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), c • B - A.mulVec (segment y B t) ∈ strictSet A B T :=
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      ((strict_open A B T).mem_nhds (by simpa [segment] using hy))
  have han := det_analytic A y B
  rcases (han 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with he | he
  · have hd := congrFun (han.eq_of_eventuallyEq analyticOnNhd_const he) 1
    have hf : IsUnit (rows A B) := Matrix.linearIndependent_row_iff_isUnit.mp hb
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hf).ne_zero
    exact (hn (by simpa [segment] using hd)).elim
  obtain ⟨t, ht, hv⟩ := (he.and hm).exists
  exact ⟨segment y B t, Matrix.linearIndependent_rows_of_det_ne_zero ht, hv⟩

private lemma no_return [Nonempty (Fin n)] {A : Sq n ℝ} {y : V n}
    (hy : cyclicCol A y) (hper : ¬ periodicFlow A) {t : ℝ} (ht : 0 < t) :
    ray A y t - y ≠ 0 := by
  intro h
  have hr : (eflow A t).mulVec y = y := sub_eq_zero.mp h
  unfold cyclicCol at hy
  have htop := hy.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi])
  refine hper ⟨t, ht, Matrix.mulVec_injective (funext fun v => ?_)⟩
  rw [Matrix.one_mulVec]
  have hv : v ∈ Submodule.span ℝ (range fun j : Fin n => (A ^ j.val).mulVec y) := by
    rw [htop]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have hc : Commute (eflow A t) (A ^ j.val) := by
      rw [flow_exp]
      exact ((Commute.refl A).smul_left t).exp_left.pow_right _
    dsimp only
    rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, hr]
  | zero => simp
  | add x y _ _ ihx ihy => rw [Matrix.mulVec_add, ihx, ihy]
  | smul r x _ ih => rw [Matrix.mulVec_smul, ih]

private lemma negative_start {A : Sq n ℝ} {y : V n}
    (p : V n →L[ℝ] ℝ) (hp : p (A.mulVec y) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo 0 δ, p (ray A y t - y) < 0 := by
  have he : eflow A 0 = 1 := by rw [flow_exp, zero_smul, NormedSpace.exp_zero]
  have hd : HasDerivAt (fun t => p (ray A y t)) (p (A.mulVec y)) 0 := by
    have hh := flow_deriv A y 0
    rw [he, Matrix.one_mulVec] at hh
    exact p.hasFDerivAt.comp_hasDerivAt 0 hh
  have hg := (hd.tendsto_slope.eventually_lt_const hp).filter_mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨δ, hδ, hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hs : slope (fun t => p (ray A y t)) 0 t < 0 := hm ht
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hs
  have hzero : ray A y 0 = y := by rw [ray, he, Matrix.one_mulVec]
  simpa only [hzero, map_sub] using hs

private lemma choose_scale [Nonempty (Fin n)] {A : Sq n ℝ} {y : V n} {T : ℝ}
    (ht : 0 < T) (hy : cyclicCol A y) (hper : ¬ periodicFlow A)
    (p : V n →L[ℝ] ℝ) (hp : p (A.mulVec y) < 0) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioc 0 T,
      p (ray A y t - y) < 0 ∨ C < r * ‖ray A y t - y‖ := by
  obtain ⟨δ, hδ, hneg⟩ := negative_start p hp
  let d := min δ T
  have hd : 0 < d := lt_min hδ ht
  have hc : Continuous (fun t => ‖ray A y t - y‖) :=
    ((continuousOn_univ.mp (flow_analytic A y).continuousOn).sub continuous_const).norm
  obtain ⟨s, hs, hm⟩ := (isCompact_Icc (a := d) (b := T)).exists_isMinOn
    (nonempty_Icc.mpr (min_le_right δ T)) hc.continuousOn
  have hs' := norm_pos_iff.mpr (no_return hy hper (hd.trans_le hs.1))
  let r := max 1 (C / ‖ray A y s - y‖ + 1)
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r, hr, fun t ht => ?_⟩
  rcases lt_or_ge t d with hlt | hle
  · exact Or.inl (hneg t ⟨ht.1, hlt.trans_le (min_le_left _ _)⟩)
  · right
    have hscale : C / ‖ray A y s - y‖ < r := (lt_add_one _).trans_le (le_max_right _ _)
    exact ((div_lt_iff₀ hs').mp hscale).trans_le
      (mul_le_mul_of_nonneg_left (hm (show t ∈ Icc d T from ⟨hle, ht.2⟩)) hr.le)

end GrowthDirection

open GrowthDirection in
theorem growth_direction {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hb : cyclicCol A B) {T : ℝ} (ht : 0 < T) (hper : ¬ periodicFlow A)
    (p : (Fin n → ℝ) →L[ℝ] ℝ) (hp : admissible A B T p) (h0 : p B = 0) (C : ℝ) :
    ∃ (y : Fin n → ℝ) (c : ℝ),
      (∀ h ∈ Set.Ioc 0 T, p (ray A y h - y) < 0 ∨ C < ‖ray A y h - y‖) ∧
      ∀ q : (Fin n → ℝ) →L[ℝ] ℝ, admissible A B T q → 0 < q (c • B - A.mulVec y) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hv := strict_integral hn A B hb ht
  obtain ⟨c, x, hx⟩ := solve_direction A B hb (∫ t in Icc 0 T, ray A B t)
  obtain ⟨y, hy, hdir⟩ := choose_cyclic A B hb c x (T := T) (hx.symm ▸ hv)
  have hneg : p (A.mulVec y) < 0 := by
    simpa [map_sub, map_smul, h0] using hdir p hp
  obtain ⟨r, hr, hscale⟩ := choose_scale ht hy hper p hneg C
  refine ⟨r • y, r*c, fun h hh => ?_, fun q hq => ?_⟩
  · have he : ray A (r • y) h - r • y = r • (ray A y h - y) := by
      rw [ray, ray, Matrix.mulVec_smul, smul_sub]
    rw [he, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
    exact (hscale h hh).imp_left (mul_neg_of_pos_of_neg hr)
  · rw [mul_smul, Matrix.mulVec_smul, ← smul_sub, map_smul, smul_eq_mul]
    exact mul_pos hr (hdir q hq)

end NonnegativeControl
