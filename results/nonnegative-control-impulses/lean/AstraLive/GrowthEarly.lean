import AstraLive.GrowthWeights

noncomputable section
namespace NonnegativeControl
open OscMatrix MeasureTheory Filter Topology
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ} {T : ℝ}

theorem ray_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) (s t : ℝ) :
    ray A B (s+t) = ray A (ray A B t) s := by
  rw [ray, eflow_add, ← Matrix.mulVec_mulVec]
  rfl

theorem growth_prior {S : ℝ} {μ : Measure ℝ}
    (hm : reaches A B x y S μ) (D : Finset ℝ)
    (he : y = ray A x T + ∑ s ∈ D, ray A B s) (hlt : S < T) :
    let h := T-S
    let g := fun s => ray A B (h+s)
    (∀ᵐ s ∂μ, h+s ∈ Set.Icc 0 T) ∧ Integrable g μ ∧
    ray A y h - y + ∑ s ∈ D, ray A B s = ∫ s, g s ∂μ := by
  intro h g
  obtain ⟨hi,hv⟩ := growth_integral hm
  let U := (Matrix.toLin' (eflow A h)).toContinuousLinearMap
  have hg : g = fun s => U (ray A B s) := by
    ext s i
    rw [show g s = ray A (ray A B s) h from ray_add A B h s]
    rfl
  have ha : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 S := ae_iff.mpr hm.2.2.1
  refine ⟨ha.mono (fun s hs => ⟨by unfold h; linarith [hs.1], by unfold h; linarith [hs.2]⟩),
    hg.symm ▸ U.integrable_comp hi, ?_⟩
  rw [hg, U.integral_comp_comm hi]
  have hu : U (ray A x S) = ray A x T := by
    change ray A (ray A x S) h = _
    rw [← ray_add, show h+S = T by unfold h; ring]
  have hy : ray A y h = ray A x T + U (∫ s, ray A B s ∂μ) := by
    change U y = _
    rw [hv,map_add,hu]
  rw [hy,he]
  abel

theorem growth_displace (p : (Fin n → ℝ) →L[ℝ] ℝ)
    (hp : admissible A B T p) (D : Finset ℝ) (hd : ∀ s ∈ D, p (ray A B s) = 0)
    (he : y = ray A x T + ∑ s ∈ D, ray A B s) {S : ℝ} {μ : Measure ℝ}
    (hm : reaches A B x y S μ) (hlt : S < T) :
    0 ≤ p (ray A y (T-S) - y) := by
  obtain ⟨ha,hi,hv⟩ := growth_prior hm D he hlt
  have h := integral_nonneg_of_ae
    (f := fun s => p (ray A B (T-S+s))) (μ := μ) (ha.mono fun s hs => hp.2 _ hs)
  rw [p.integral_comp_comm hi, ← hv, map_add, map_sum, Finset.sum_eq_zero hd,add_zero] at h
  exact h


theorem growth_distance (q : (Fin n → ℝ) →L[ℝ] ℝ)
    (hq : ∀ t, q (ray A B t) = 1) (hq' : ∀ t v, q (ray A v t - v) = 0)
    (D : Finset ℝ) (he : y = ray A x T + ∑ s ∈ D, ray A B s)
    {S : ℝ} {μ : Measure ℝ} (hm : reaches A B x y S μ) (hlt : S < T)
    {K : ℝ} (hk : ∀ t ∈ Set.Icc 0 T, ‖ray A B t‖ ≤ K) :
    ‖ray A y (T-S) - y‖ ≤ K * D.card + ‖∑ s ∈ D, ray A B s‖ := by
  have : IsFiniteMeasure μ := hm.2.1
  obtain ⟨ha,hi,hv⟩ := growth_prior hm D he hlt
  have mass : μ.real Set.univ = D.card := by
    have h := q.integral_comp_comm hi
    rw [← hv,map_add,hq',zero_add,map_sum] at h
    simpa [hq] using h
  have hh := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun s => ray A B (T-S+s)) (ha.mono (fun s hs => hk _ hs))
  rw [← hv,mass] at hh
  have hl := norm_sub_le (ray A y (T-S)-y+∑ s ∈ D, ray A B s) (∑ s ∈ D, ray A B s)
  rw [add_sub_cancel_right] at hl
  exact hl.trans (add_le_add_left hh _)

end NonnegativeControl
