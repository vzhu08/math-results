import AstraLive.Mesh
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh

def X (s : ℝ) := Real.exp (-(Real.pi^2)*s)

/-- Tilt both controls by the first mode. Map the chosen side to the positive
axis with one point removed, and reflect the opposite side onto the negative axis. -/
def wrap (μ : Bool → Measure ℝ) (i : Bool) (a : ℝ) : Measure ℝ :=
  (((μ i).restrict {a}ᶜ).withDensity (fun s => ENNReal.ofReal (X s))).map X +
    ((μ (!i)).withDensity (fun s => ENNReal.ofReal (X s))).map (fun s => -X s)

variable {c T : ℝ} {b : ℕ → ℝ} {μ : Bool → Measure ℝ}

namespace Fold

lemma cts : Continuous X := (continuous_const.mul continuous_id).rexp

lemma cts_neg : Continuous (fun s => -X s) := cts.neg

lemma pos (s : ℝ) : 0 < X s := Real.exp_pos _

lemma anti : Antitone X :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (sq_nonneg _)))

lemma bound {s : ℝ} (hs : 0 ≤ s) : X s ≤ 1 := by
  simpa [X] using anti hs

lemma support (hf : Feasible c b T μ) (i : Bool) : ∀ᵐ s ∂μ i, s ∈ Icc 0 T :=
  ae_iff.mpr (hf.1 i).2

lemma tilt_le {ν : Measure ℝ} (hs : ∀ᵐ s ∂ν, s ∈ Icc 0 T) :
    ν.withDensity (fun s => ENNReal.ofReal (X s)) ≤ ν := by
  apply le_trans _ (withDensity_one (μ := ν)).le
  exact withDensity_mono (hs.mono fun s h => ENNReal.ofReal_le_one.mpr (bound h.1))

lemma tilt_finite {ν : Measure ℝ} [IsFiniteMeasure ν] (hs : ∀ᵐ s ∂ν, s ∈ Icc 0 T) :
    IsFiniteMeasure (ν.withDensity (fun s => ENNReal.ofReal (X s))) :=
  ⟨(tilt_le hs univ).trans_lt (measure_lt_top _ _)⟩

lemma supported_int {ν : Measure ℝ} [IsFiniteMeasure ν] (hs : ∀ᵐ s ∂ν, s ∈ Icc 0 T)
    {f : ℝ → ℝ} (h : Continuous f) : Integrable f ν := by
  have hi := (h.integrableOn_Icc (a := 0) (b := T) (μ := ν)).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

lemma map_int {ν : Measure ℝ} [IsFiniteMeasure ν] (hs : ∀ᵐ s ∂ν, s ∈ Icc 0 T)
    {g f : ℝ → ℝ} (hg : Continuous g) (h : Continuous f) :
    Integrable f ((ν.withDensity (fun s => ENNReal.ofReal (X s))).map g) :=
  (integrable_map_measure h.aestronglyMeasurable hg.aemeasurable).mpr
    ((supported_int hs (h.comp hg)).mono_measure (tilt_le hs))

lemma push_integral (ν : Measure ℝ) {g f : ℝ → ℝ} (hg : Continuous g) (h : Continuous f) :
    (∫ x, f x ∂((ν.withDensity (fun s => ENNReal.ofReal (X s))).map g)) =
      ∫ s, X s * f (g s) ∂ν := by
  rw [integral_map hg.aemeasurable h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul cts.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with s
  rw [ENNReal.toReal_ofReal (pos s).le, smul_eq_mul]

end Fold

theorem wrap_finite (hf : Feasible c b T μ) (i : Bool) (a : ℝ) :
    IsFiniteMeasure (wrap μ i a) := by
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => (hf.1 j).1
  have h₁ := Fold.tilt_finite (ae_restrict_of_ae (s := ({a} : Set ℝ)ᶜ) (Fold.support hf i))
  have h₂ := Fold.tilt_finite (Fold.support hf (!i))
  unfold wrap
  infer_instance

theorem wrap_support (hf : Feasible c b T μ) (i : Bool) {a l u : ℝ}
    (hg : ∀ᵐ s ∂μ i, s ≠ a → s ≤ l ∨ u ≤ s) :
    wrap μ i a (Icc (-1) (X u) ∪ Icc (X l) 1)ᶜ = 0 := by
  have hm : MeasurableSet (Icc (-1) (X u) ∪ Icc (X l) 1) :=
    measurableSet_Icc.union measurableSet_Icc
  rw [wrap, add_apply, Measure.map_apply Fold.cts.measurable hm.compl,
    Measure.map_apply Fold.cts_neg.measurable hm.compl, add_eq_zero]
  constructor
  · apply withDensity_absolutelyContinuous
    have h : ∀ᵐ s ∂(μ i).restrict {a}ᶜ, X s ∈ Icc (-1) (X u) ∪ Icc (X l) 1 := by
      apply (ae_restrict_iff' (measurableSet_singleton a).compl).mpr
      filter_upwards [hg, Fold.support hf i] with s hs ht
      intro hne
      rcases hs hne with h|h
      · exact Or.inr ⟨Fold.anti h, Fold.bound ht.1⟩
      · exact Or.inl ⟨(neg_nonpos.mpr zero_le_one).trans (Fold.pos s).le, Fold.anti h⟩
    exact ae_iff.mp h
  · apply withDensity_absolutelyContinuous
    have h : ∀ᵐ s ∂μ (!i), -X s ∈ Icc (-1) (X u) ∪ Icc (X l) 1 := by
      filter_upwards [Fold.support hf (!i)] with s hs
      exact Or.inl ⟨neg_le_neg (Fold.bound hs.1), (neg_nonpos.mpr (Fold.pos s).le).trans
        (Fold.pos u).le⟩
    exact ae_iff.mp h

theorem wrap_integral (hf : Feasible c b T μ) (i : Bool) (a : ℝ)
    {f : ℝ → ℝ} (h : Continuous f) :
    (∫ x, f x ∂wrap μ i a) + (μ i).real {a} * (X a * f (X a)) =
      (∫ s, X s * f (X s) ∂μ i) + (∫ s, X s * f (-X s) ∂μ (!i)) := by
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => (hf.1 j).1
  have hi := Fold.map_int (ae_restrict_of_ae (s := ({a} : Set ℝ)ᶜ) (Fold.support hf i))
    Fold.cts h
  have hj := Fold.map_int (Fold.support hf (!i)) Fold.cts_neg h
  rw [wrap, integral_add_measure hi hj, Fold.push_integral _ Fold.cts h,
    Fold.push_integral _ Fold.cts_neg h]
  have hc' : Continuous (fun s => X s * f (X s)) := Fold.cts.mul (h.comp Fold.cts)
  have hs := integral_add_compl (measurableSet_singleton a)
    (Fold.supported_int (Fold.support hf i) hc')
  rw [integral_singleton, smul_eq_mul] at hs
  rw [add_comm, ← add_assoc, hs]

end HeatBoundary.Mesh
