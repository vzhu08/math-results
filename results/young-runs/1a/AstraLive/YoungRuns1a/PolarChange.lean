import AstraLive.YoungRuns1a.Ellipse

namespace YoungRuns1a
open MeasureTheory Set Real
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem half_angle {g : ℝ → E} (h : Continuous g) :
    (∫ t in -π..π, g t) = π • ∫ w in (0:ℝ)..1, g (π*w) + g (π*w-π) := by
  have hc : Continuous (fun w => g (π*w)) := by fun_prop
  have hd : Continuous (fun w => g (π*w-π)) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    smul_add,intervalIntegral.smul_integral_comp_mul_left g,
    intervalIntegral.smul_integral_comp_mul_left (fun t => g (t-π)),
    intervalIntegral.integral_comp_sub_right, mul_zero,mul_one,sub_self,zero_sub,
    add_comm,intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)]

def chartPoint (ρ r w : ℝ) := circlePoint ρ r (π*w)

theorem circle_opposite (ρ r t : ℝ) :
    circlePoint ρ r (t-π) = circlePoint ρ (-r) t := by
  simp [circlePoint,Real.cos_sub_pi,Real.sin_sub_pi]

theorem arc_integral {f : Angle → E} (hf : Continuous f) (ρ r : ℝ) :
    (∫ t in Ioo (-π) π, r • area ρ • f (circlePoint ρ r t)) =
      r • ∫ w in (0:ℝ)..1,
        jac ρ • (f (chartPoint ρ r w) + f (chartPoint ρ (-r) w)) := by
  have hc : Continuous (fun t => f (circlePoint ρ r t)) := by unfold circlePoint; fun_prop
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_smul,intervalIntegral.integral_smul,half_angle hc,
    intervalIntegral.integral_smul,← mul_smul]
  simp only [chartPoint,circle_opposite,jac,mul_smul]

theorem finite_radius {G : Angle → E} (h : Continuous G)
    (hz : ∀ p : Angle, 1 ≤ p.1 → G p = 0) :
    (∫ p in polarCoord.target, G p) =
      ∫ r in (0:ℝ)..1, ∫ t in Ioo (-π) π, G (r,t) := by
  let box := Ioc (0:ℝ) 1 ×ˢ Ioo (-π) π
  have hs : box ⊆ polarCoord.target := fun _ hp => ⟨hp.1.1,hp.2⟩
  have he : (∫ p in box, G p) = ∫ p in polarCoord.target, G p := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      polarCoord.open_target.measurableSet hs
    intro p hp
    exact hz p (le_of_not_gt fun hh => hp.2 ⟨⟨hp.1.1,hh.le⟩,hp.1.2⟩)
  have hi : IntegrableOn G box volume :=
    (h.integrableOn_Icc (a := (0,-π)) (b := (1,π))).mono_set
      (fun _ hp => ⟨⟨hp.1.1.le,hp.2.1.le⟩,hp.1.2,hp.2.2.le⟩)
  rw [← he,intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_prod (μ := volume) (ν := volume) _ hi

theorem polar_integral {ρ : ℝ} (hp : 0 < ρ) {f : Angle → E} (hf : Continuous f)
    (hz : ∀ p : Angle, ρ/4 ≤ ‖p‖ → f p = 0) :
    (∫ p, f p) = ∫ r in (0:ℝ)..1, r • ∫ w in (0:ℝ)..1,
      jac ρ • (f (chartPoint ρ r w) + f (chartPoint ρ (-r) w)) := by
  let G (p : Angle) := p.1 • area ρ • f (stretch ρ (polarCoord.symm p))
  have hc : Continuous G := by unfold G; fun_prop
  have hg (p : Angle) (hr : 1 ≤ p.1) : G p = 0 := by
    change p.1 • area ρ • f (circlePoint ρ p.1 p.2) = 0
    rw [hz _ (circle_lower hp hr _),smul_zero,smul_zero]
  rw [stretch_integral hp,← integral_comp_polarCoord_symm,finite_radius hc hg]
  exact intervalIntegral.integral_congr (fun r _ => arc_integral hf ρ r)

end
end YoungRuns1a
