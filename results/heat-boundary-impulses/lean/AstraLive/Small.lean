import AstraLive.Concentration

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Sep

def total (μ : Bool → Measure ℝ) (p : ℕ → ℝ) :=
  (∫ s, |poly p false s| ∂μ false) + (∫ s, |poly p true s| ∂μ true)

theorem Family.small {c T : ℝ} {b B q : ℕ → ℝ} {S : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (H : Family c T b B q S r) (hb : Tendsto b atTop (𝓝 0))
    {μ : Bool → Measure ℝ} (hf : Feasible c b T μ) :
    Tendsto (fun k => total μ (r k)) atTop (𝓝 0) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => (hf.1 i).1
  choose D hD hfloor using H.floor
  have hu (j : Bool) (k : ℕ) :
      (∫ s, |poly (r k) j s| ∂μ j) ≤
        (∫ s, poly (r k) j s ∂μ j) + (μ j).real univ * (2 * D j k) := by
    have hi := int_of_support (hf.1 j).2 (poly_cts (H.test k).fin j)
    have h := integral_mono_ae hi.abs (hi.add (integrable_const (2 * D j k))) (by
      filter_upwards [show ∀ᵐ s ∂μ j, s ∈ Icc 0 T from ae_iff.mpr (hf.1 j).2] with s hs
      change |poly (r k) j s| ≤ poly (r k) j s + 2 * D j k
      exact abs_le.mpr ⟨by linarith [(hfloor j k).2 s hs],by linarith [(hfloor j k).1]⟩)
    simpa only [Pi.add_def, integral_add hi (integrable_const _), integral_const, smul_eq_mul] using h
  have hlim := ((H.gap hb).add (((hD false).const_mul 2).const_mul ((μ false).real univ))).add
    (((hD true).const_mul 2).const_mul ((μ true).real univ))
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro k
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  · intro k
    have h := (H.test k).sep
    have e := difference (T := T) (S := S k) (c := c) (b := b) (H.test k).fin
    rw [pair_int hf (H.test k).fin (H.test k).zero] at e
    unfold total
    linarith [hu false k, hu true k]

end Sep
end HeatBoundary
