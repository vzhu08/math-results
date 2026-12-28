import AstraLive.GrowthBase
import AstraLive.OscCone
import AstraLive.GrowthWeights
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Composition

namespace NonnegativeControl
open MeasureTheory

theorem growth_cover {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hb : cyclicCol A B) (x y : Fin n → ℝ) (T : ℝ) (ht : 0 < T)
    (hi : IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ} T ∨
      IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ ∧ regularInput S μ} T) :
    ∃ (p : (Fin n → ℝ) →L[ℝ] ℝ) (D : Finset ℝ), admissible A B T p ∧
      (∀ t ∈ D, t ∈ Set.Icc 0 T ∧ p (ray A B t) = 0) ∧
      (∀ μ, reaches A B x y T μ → μ (↑D : Set ℝ)ᶜ = 0) := by
  let z := fun s => y - ray A x s
  have hz : Continuous z := continuous_const.sub (ray_cont A x)
  have hc := ray_cont A B
  have hearly (S : ℝ) (hS : 0 < S) (hlt : S < T) (g : ℝ → ℝ) (hg : Continuous g)
      (hg0 : ∀ s, 0 ≤ g s) : z S ≠ ∫ s in Set.Icc 0 S, g s • ray A B s := by
    intro he
    obtain ⟨μ, hfin, hsup, hbd, hint⟩ := smooth_measure (ray A B) hc S g hg hg0
    have hm : reaches A B x y S μ := by
      have hmem : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 S := ae_iff.mpr hsup
      have hμ : Integrable (ray A B) (μ.restrict (Set.Icc 0 S)) := hc.integrableOn_Icc
      rw [Measure.restrict_eq_self_of_ae_mem hmem] at hμ
      refine ⟨hS.le, hfin, hsup, fun i => ?_⟩
      have heq : (∫ s, ray A B s i ∂μ) = (∫ s, ray A B s ∂μ) i :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hμ
      rw [heq, ← hint, ← he]
      exact (add_sub_cancel _ _).symm
    apply hlt.not_ge
    rcases hi with h | h
    · exact h.1 (show ∃ μ, reaches A B x y S μ from ⟨μ,hm⟩)
    · exact h.1 (show ∃ μ, reaches A B x y S μ ∧ regularInput S μ from ⟨μ,hm,hbd⟩)
  obtain ⟨p,hp,hpz,hpc⟩ := boundary (ray A B) z hc hz ht hearly
  have han : AnalyticOnNhd ℝ (p ∘ ray A B) Set.univ := fun t h =>
    (p.analyticAt (ray A B t)).comp (OscMatrix.flow_analytic A B t h)
  let Z := {t | t ∈ Set.Icc 0 T ∧ p (ray A B t) = 0}
  have hZ : Z.Finite := by
    by_contra hinf
    obtain ⟨u, -, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      isCompact_Icc (fun _ h => h.1)
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hu
    have hsub : Z ⊆ {t | (p ∘ ray A B) t = 0} := fun _ h => h.2
    have hzero := han.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
      (Set.mem_univ u) (closure_mono (Set.sdiff_subset_sdiff_left hsub) hu)
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact hp (OscMatrix.flow_separate A B hb p (fun t => hzero (Set.mem_univ t)))
  refine ⟨p,hZ.toFinset,⟨hp,hpc⟩,fun _ h => hZ.mem_toFinset.mp h,?_⟩
  intro μ hm
  obtain ⟨hμ,hv⟩ := growth_integral hm
  have hmem : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 T := ae_iff.mpr hm.2.2.1
  have hpos : 0 ≤ᵐ[μ] (fun s => p (ray A B s)) := hmem.mono hpc
  have he : (∫ s, p (ray A B s) ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hpos)
    rw [p.integral_comp_comm hμ]
    unfold z at hpz
    rwa [hv, add_sub_cancel_left] at hpz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos (p.integrable_comp hμ)).mp he
  exact ae_iff.mp (show ∀ᵐ s ∂μ, s ∈ (↑hZ.toFinset : Set ℝ) from
    (hmem.and hzero).mono fun _ h => hZ.mem_toFinset.mpr h)

end NonnegativeControl
