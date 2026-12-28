import AstraLive.Limits
import AstraLive.Clip

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary
namespace Sep

variable {c T : ℝ} {B b q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {S : ℕ → ℝ}

/-- Only the shrinking interval beyond the test horizon needs a correction.
Evaluate at an actual minimum there. Its location tends to T, so the
correction goes to zero without any derivative estimate. -/
lemma Family.floor (H : Family c T b B q S r) (i : Bool) :
    ∃ D : ℕ → ℝ, Tendsto D atTop (𝓝 0) ∧ ∀ k, 0 ≤ D k ∧
      ∀ s ∈ Icc 0 T, 0 ≤ poly (r k) i s + D k := by
  choose x hx hm using fun k => isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (H.right k).le) (poly_cts (H.test k).fin i).continuousOn
  have hl : Tendsto x atTop (𝓝 T) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    H.time tendsto_const_nhds (fun k => (hx k).1) (fun k => (hx k).2)
  have hh := H.nonneg i T ⟨H.pos, le_rfl⟩
  refine ⟨fun k => max 0 (-poly (r k) i (x k)), ?_, fun k => ⟨le_max_left _ _, ?_⟩⟩
  · simpa only [max_eq_left (neg_nonpos.mpr hh)] using
      (tendsto_const_nhds (x := 0)).max (H.poly_limit i H.pos hl).neg
  · intro s hs
    rcases le_total s (S k) with h | h
    · exact add_nonneg ((H.test k).nonneg i s ⟨hs.1, h⟩) (le_max_left _ _)
    · have : poly (r k) i (x k) ≤ poly (r k) i s := hm k ⟨h,hs.2⟩
      linarith [le_max_right (0 : ℝ) (-poly (r k) i (x k))]

/-- One limiting pair of series works for every optimizer, with no selection
of a subsequence depending on the optimizing measures. -/
theorem Family.support (H : Family c T b B q S r) (hb : Tendsto b atTop (𝓝 0))
    {μ : Bool → Measure ℝ} (hf : Feasible c b T μ) (hz : ∀ i, μ i {0} = 0) (i : Bool) :
    μ i {s | s ∈ Ioc 0 T ∧ poly q i s = 0}ᶜ = 0 := by
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => (hf.1 j).1
  choose D hD hfloor using H.floor
  have hmem (j : Bool) : ∀ᵐ s ∂μ j, s ∈ Ioc 0 T := by
    have h0 : ∀ᵐ s ∂μ j, s ≠ 0 := ae_iff.mpr (by simpa using hz j)
    filter_upwards [h0, show ∀ᵐ s ∂μ j, s ∈ Icc 0 T from ae_iff.mpr (hf.1 j).2]
      with s hs ht
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hs), ht.2⟩
  have hi (j : Bool) (k : ℕ) : Integrable (poly (r k) j) (μ j) :=
    int_of_support (hf.1 j).2 (poly_cts (H.test k).fin j)
  have hl (j : Bool) : ∀ᵐ s ∂μ j,
      Tendsto (fun k => poly (r k) j s) atTop (𝓝 (poly q j s)) := by
    filter_upwards [hmem j] with s hs
    exact H.poly_limit j hs.1 tendsto_const_nhds
  let I := fun j : Bool => ∫ s, clip (poly q j s) ∂μ j
  have hI (j : Bool) : 0 ≤ I j := integral_nonneg fun _ =>
    le_min (le_max_right _ _) zero_le_one
  have hu (j : Bool) (k : ℕ) :
      (∫ s, clip (poly (r k) j s) ∂μ j) ≤
        (∫ s, poly (r k) j s ∂μ j) + (μ j).real univ * D j k := by
    apply clip_le (hi j k) (hfloor j k).1
    filter_upwards [hmem j] with s hs
    exact (hfloor j k).2 s ⟨hs.1.le, hs.2⟩
  have hzI : I false + I true ≤ 0 := by
    have h₁ := (clip_limit (hi false) (hl false)).add (clip_limit (hi true) (hl true))
    have h₂ := ((H.gap hb).add ((hD false).const_mul ((μ false).real univ))).add
      ((hD true).const_mul ((μ true).real univ))
    simp only [mul_zero, add_zero] at h₂
    apply le_of_tendsto_of_tendsto' h₁ h₂
    intro k
    have h := (H.test k).sep
    have e := difference (T := T) (S := S k) (c := c) (b := b) (H.test k).fin
    rw [pair_int hf (H.test k).fin (H.test k).zero] at e
    linarith [hu false k, hu true k]
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hi i k).aestronglyMeasurable) (hl i)
  have hem : I i ≤ 0 := by cases i <;> linarith [hI true, hI false]
  have he := clip_zero hmeas ((hmem i).mono (H.nonneg i)) hem
  exact ae_iff.mp ((hmem i).and he)

end Sep
end HeatBoundary
