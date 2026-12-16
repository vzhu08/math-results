import AstraLive.HProfileDecay
import AstraLive.PeerBandEntry

/- H specialization of WaveDecay. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set
open scoped Topology InnerProductSpace
noncomputable section

variable {a s : ℝ} {F : Operator}

theorem mixed_localized (ha : Admissible a s) (hb : Admissible (2*a) s)
    (hc : 2*a ≤ 1/3) (h : Represents (localWave a s) F) :
    Localized F := by
  rw [← bands_cut] at h
  apply localized_of_decay
  intro m
  choose C hC using fun i => profile_decay ha hb hc i m
  let D : ℝ := ∑ i : Band, ∑ _ : Order3, 11^m * C i
  have hd (p q : Cell) :
      radius (liftCell q - liftCell p)^m * ‖entry F (liftCell p) (liftCell q)‖ ≤ D := by
    rw [mixed_entries h (fun i n => (profiles_smooth ha.1 ha.2 i n).1.continuous)]
    have hp := pow_nonneg (radius_pos (liftCell q - liftCell p)).le m
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mixedTerm, norm_mul, Complex.norm_conj, sign3_norm, one_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radius_pos _).le
      (frequency_bound p q i r) m) (norm_nonneg _)).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i _ _) (by positivity)
  refine ⟨max D 0,fun x d => ?_⟩
  by_cases he : Quadrant x ∧ Quadrant (x+d)
  · have hle := hd (lowerPoint x) (lowerPoint (x+d))
    rw [lift_lower he.1, lift_lower he.2, add_sub_cancel_left] at hle
    exact le_max_of_le_left hle
  · rw [h.entry_off he, norm_zero, mul_zero]
    exact le_max_right _ _

theorem localized_small : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℝ, ‖s‖ ≤ a →
    ∀ F : Operator, Represents (localWave a s) F → Localized F := by
  have ht : Tendsto (fun a : ℝ => 2*a) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := (2:ℝ))).mul
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos (by norm_num : (0:ℝ) < 2) (show 0 < a from ha)
  filter_upwards [admissible_small,ht.eventually admissible_small,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/6)] with a h h' hsmall
  intro s hs F hf
  exact mixed_localized (h s hs) (h' s (by linarith [hsmall.1])) (by linarith [hsmall.2]) hf

theorem inverse_of_residual :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ F : Operator, Represents (localWave a 0) F ∧
      ∀ B : Operator, (∀ u : Lattice, FiniteInput u → ‖⟪B u,u⟫_ℂ‖ ≤ ‖u‖^2) →
      (∀ u, Rapid (B u)) → ∃ Q : rapidSpace ≃ₗ[ℂ] rapidSpace, ∀ u : rapidSpace,
        (Q u).val = (correctedBase a F+B) u.val := by
  filter_upwards [admissible_small,localized_small,self_mem_nhdsWithin] with a ha hl hp
  have h0 : ‖(0:ℝ)‖ ≤ a := by rw [norm_zero]; exact le_of_lt hp
  obtain ⟨F,hF⟩ := mixed_exists (ha 0 h0)
  exact ⟨F,hF,fun _ hb hs => mixed_inverse (ha 0 h0) hF (hl 0 h0 F hF) hb hs⟩

end
end YoungRuns1b
