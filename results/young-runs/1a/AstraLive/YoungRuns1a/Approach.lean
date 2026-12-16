import AstraLive.YoungRuns1a.CornerEnergy

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

variable {t : ℝ}

theorem subcritical_mass (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    1/2 - t ≤ criticalParameter t := by
  have hd : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
  have hd' : 1-t+t^2 ≤ 1 := by nlinarith
  unfold criticalParameter
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht,
    mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hu)]

/-- Near criticality a slightly weaker constant suffices for both
nonvanishing tests. It is uniform all the way to the critical point. -/
theorem approach_energy (ht : 49/100 ≤ t) (hu : t ≤ 1/2) (u : Lattice) :
    energy u ≤ 24 * (⟪L t u, u⟫_ℂ).re := by
  have ht₀ : 0 ≤ t := by linarith
  have hgap : 1/24 ≤ gapConstant t := by
    have hd : 0 < 1-t+t^2 := by nlinarith [sq_nonneg t]
    have he : 0 < 1+t+t^2 := by positivity
    unfold gapConstant
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by norm_num) ht 3, pow_le_pow_left₀ ht₀ hu 2,
      pow_le_pow_left₀ ht₀ hu 4]
  have hm := (sub_nonneg.mpr hu).trans (subcritical_mass ht₀ hu)
  linarith only [quadrant_gap ht₀ hu u, mul_nonneg hm (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_right hgap (energy_nonneg u)]

theorem resolvent_source (ht : 0 ≤ t) (hu : t < 1/2) (u : Lattice) :
    L t (resolvent t u) = u := by
  have hn : ‖(t : ℂ)‖ < 1/2 := by rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact hu
  rw [resolvent, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (L_unit hn), one_apply_eq_self]

theorem resolvent_energy (ht : 49/100 ≤ t) (hu : t < 1/2) (b : Lattice) :
    Real.sqrt (energy (resolvent t (tailDifference b))) ≤ 24 * ‖b‖ := by
  let u := resolvent t (tailDifference b)
  have h := approach_energy ht hu.le u
  have he : L t u = tailDifference b := resolvent_source (by linarith) hu _
  rw [he] at h
  have hl := h.trans (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (tail_pairing b u)) (by norm_num))
  by_contra! hn
  change 24 * ‖b‖ < Real.sqrt (energy u) at hn
  have hp : 0 < Real.sqrt (energy u) := lt_of_le_of_lt (by positivity) hn
  nlinarith only [hl, Real.sq_sqrt (energy_nonneg u), mul_lt_mul_of_pos_right hn hp]

theorem resolvent_pair_bound (ht : 49/100 ≤ t) (hu : t < 1/2) (a b : Lattice) :
    ‖⟪J (tailDifference a), resolvent t (tailDifference b)⟫_ℂ‖ ≤ 24 * ‖a‖ * ‖b‖ := by
  rw [J_inner]
  refine (tail_pairing _ _).trans ?_
  rw [J_energy, mul_comm 24 ‖a‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (resolvent_energy ht hu _) (norm_nonneg _)

/-- Uniform strict margins before passing to a scalar limit. No ℓ²
solution at the critical point is required. -/
theorem corner_margins (ht : 49/100 ≤ t) (hu : t < 1/2) (b : Lattice)
    (hb : ‖b‖^2 = cornerTailSq) :
    ‖(resolvent t (tailDifference b)).val 0‖ ≤ 7 ∧
      ‖⟪J (tailDifference b), resolvent t (tailDifference b)⟫_ℂ‖ ≤ 4 := by
  have htail := hb.trans_lt corner_value_enclosures.2.2.2
  let u := resolvent t (tailDifference b)
  have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (resolvent_energy ht hu b) 2
  rw [Real.sq_sqrt (energy_nonneg _)] at he
  constructor
  · change ‖u.val 0‖ ≤ _
    change energy u ≤ _ at he
    nlinarith only [origin_energy u, he, htail, sq_nonneg (‖u.val 0‖ - 7)]
  · exact (resolvent_pair_bound ht hu b b).trans (by nlinarith only [htail])

end
end YoungRuns1a
