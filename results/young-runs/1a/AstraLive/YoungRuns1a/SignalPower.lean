import AstraLive.YoungRuns1a.Signal

namespace YoungRuns1a
open MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section

theorem signal_partial (u : Lattice) (s : Finset Cell) :
    powerIntegral (fun θ => ∑ p ∈ s, signalTerm u p θ) ≤ 6 * ‖u‖^2 := by
  let v : Cell → ℂ := fun p => conj (u.val (liftCell p))
  have he (θ : Angle) : ∑ p ∈ s, signalTerm u p θ = conj (elementary s v θ) := by
    simp only [signalTerm, elementary, v, map_sum, map_mul, starRingEnd_self_apply]
  simp only [powerIntegral, he, Complex.norm_conj, elementary_parseval, v]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := (lattice_norm_sum u).summable.sum_le_tsum (s.image liftCell)
    (fun _ _ => sq_nonneg _)
  rw [Finset.sum_image lift_injective.injOn, (lattice_norm_sum u).tsum_eq] at h
  exact h

theorem power_signal {u : Lattice} (hu : Rapid u) :
    powerIntegral (signal u) ≤ 6 * ‖u‖^2 := by
  let g (θ : Angle) := conj (signal u θ)
  have hg : Continuous g := Complex.continuous_conj.comp (signal_continuous hu)
  have hsum := integrate_series (signalTerm_continuous u) (signal_majorant hu) (signal_dom u) hg
  have he : (∫ θ, signal u θ * g θ ∂torus) = (powerIntegral (signal u) : ℂ) := by
    simp only [powerIntegral, g, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal]
  have he' : powerIntegral g = powerIntegral (signal u) := by simp [powerIntegral, g]
  change HasSum _ (∫ θ, signal u θ * g θ ∂torus) at hsum
  rw [he] at hsum
  have hnorm : 2 * ‖(powerIntegral (signal u) : ℂ)‖ ≤ 6 * ‖u‖^2 + powerIntegral g := by
    have ht : Tendsto (fun s : Finset Cell => ∑ p ∈ s, ∫ θ, signalTerm u p θ * g θ ∂torus)
        atTop (𝓝 (powerIntegral (signal u) : ℂ)) := hsum
    refine le_of_tendsto' (ht.norm.const_mul (2:ℝ)) ?_
    intro s
    have hi (p : Cell) : Integrable (fun θ => signalTerm u p θ * g θ) torus :=
      integrable_torus ((signalTerm_continuous _ _).mul hg)
    have hc : Continuous (fun θ => ∑ p ∈ s, signalTerm u p θ) :=
      continuous_finsetSum _ (fun p _ => signalTerm_continuous _ p)
    have hp := power_product hc hg 1
    simp only [Finset.sum_mul, integral_finsetSum _ (fun p _ => hi p),
      mul_one, one_pow, one_mul] at hp
    exact hp.trans (add_le_add (signal_partial u s) le_rfl)
  rw [Complex.norm_real, Real.norm_of_nonneg (power_nonneg _), he'] at hnorm
  linarith

theorem finite_rapid {u : Lattice} (h : FiniteInput u) : Rapid u := by
  obtain ⟨s,hs⟩ := h
  apply rapid_of_moments
  intro m
  exact summable_of_ne_finset_zero (s := s) fun x hx => by simp [hs x hx]

theorem rapid_dense : DenseRange rapidSpace.subtypeL := by
  intro u
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) u) ?_
  filter_upwards with s
  refine ⟨⟨_,finite_rapid ⟨s,?_⟩⟩,rfl⟩
  intro x hx
  change (∑ y ∈ s, lp.single 2 y (u.val y) : Lattice).val x = 0
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro y hy
  simp [lp.single_apply, show x ≠ y from fun he => hx (he.symm ▸ hy)]

end
end YoungRuns1a
