import AstraLive.HCoercivity
import AstraLive.HCutProfiles

/- H specialization of Mixed. -/
namespace YoungRuns1b
open YoungRuns1a
open MeasureTheory Filter
open scoped Topology InnerProductSpace
noncomputable section

def Admissible (a s : ℝ) := 0 < a ∧ ∀ θ, ‖θ‖ ≤ 2*a → ProfileRegular (s,θ)

theorem admissible_small :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℝ, ‖s‖ ≤ a → Admissible a s := by
  filter_upwards [local_box regular_near, self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))]
    with a ha hp
  exact fun s hs => ⟨hp,ha s hs⟩

variable {a s : ℝ} {F B : Operator}

theorem mixed_exists (h : Admissible a s) : ∃ F, Represents (localWave a s) F :=
  (localWave_bound h.1 h.2).operator (by norm_num) (localWave_continuous h.1 h.2)

theorem mixed_error (h : Admissible a s) (hf : Represents (localWave a s) F)
    (u : Lattice) (hu : FiniteInput u) :
    captured (cutoff a) u ≤ (⟪F u,u⟫_ℂ).re + ‖u‖^2 :=
  near_cut_form (cutoff_smooth a).continuous (cutoff_abs _) hf (localWave_continuous h.1 h.2)
    (error_bound h.1 h.2) hu

theorem mixed_coercive (h : Admissible a s) (hf : Represents (localWave a s) F) :
    ∀ u, 5 * ‖u‖^2 ≤ (⟪correctedBase a F u,u⟫_ℂ).re :=
  (correction_coercive h.1 (cutoff_smooth a).continuous (cutoff_nonneg a) (cutoff_inner h.1)
    (mixed_error h hf) (B := 0) (by simp)).1

/-- For all sufficiently small cutoffs and all parameters in the
corresponding box, the actual mixed integral is a bounded operator.
Its sum with the scaled critical kernel is strictly coercive. -/
theorem mixed_wave :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℝ, ‖s‖ ≤ a → ∃ F : Operator,
      (∀ u : Lattice, Rapid u → ∀ p : Cell, (F u).val (liftCell p) =
        ∫ θ, (cutoff a θ : ℂ) * wave (radialT s) (X θ) (Y θ) (Z θ) p.1 p.2 *
          signal u θ ∂torus) ∧
      (∀ u : Lattice, Rapid u → ∀ x, ¬ Quadrant x → (F u).val x = 0) ∧
      ∀ u, 5 * ‖u‖^2 ≤ (⟪((scaleM a : ℂ) • L criticalH + F) u,u⟫_ℂ).re := by
  filter_upwards [admissible_small] with a ha
  intro s hs
  obtain ⟨F,hF⟩ := mixed_exists (ha s hs)
  exact ⟨F, fun _ hu p => hF.apply hu p, fun _ hu _ hx => hF.off hu hx,
    mixed_coercive (ha s hs) hF⟩

theorem mixed_inverse (h : Admissible a 0) (hf : Represents (localWave a 0) F)
    (hl : Localized F) (hb : ∀ u : Lattice, FiniteInput u → ‖⟪B u,u⟫_ℂ‖ ≤ ‖u‖^2)
    (hs : ∀ u, Rapid (B u)) :
    ∃ Q : rapidSpace ≃ₗ[ℂ] rapidSpace, ∀ u : rapidSpace,
      (Q u).val = (correctedBase a F+B) u.val :=
  corrected_inverse h.1 (cutoff_smooth a).continuous (cutoff_nonneg _) (cutoff_inner h.1)
    (mixed_error h hf) hb hl hs

end
end YoungRuns1b
