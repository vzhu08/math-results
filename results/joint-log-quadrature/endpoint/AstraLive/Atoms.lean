import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
noncomputable section
namespace LogMoment

private def excess (r x : ℝ) := x + x ^ r - 2

/-- Approach 1 from below while preserving the strict support constraint. -/
private lemma pick_lower (r C v : ℝ) (hv : 1 < v) (hc : v < C)
    (hneg : (1 + r) * v * Real.log v - v - v ^ r + 2 < 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ v < C * u ∧
      excess r v * (u * Real.log u) - excess r u * (v * Real.log v) < 0 := by
  let f := fun x : ℝ =>
    excess r v * (x * Real.log x) - excess r x * (v * Real.log v)
  have hlog : HasDerivAt (fun x : ℝ => x * Real.log x) 1 1 := by
    have h := (hasDerivAt_id' (1 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero)
    simp only [Real.log_one, inv_one, mul_zero, one_mul, zero_add] at h
    exact h
  have hw : HasDerivAt (excess r) (1 + r) 1 := by
    have hp := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := r) (Or.inl one_ne_zero)
    simp only [Real.one_rpow, mul_one] at hp
    exact ((hasDerivAt_id' (1 : ℝ)).add hp).sub_const 2
  have hd : HasDerivAt f (excess r v * 1 - (1 + r) * (v * Real.log v)) 1 :=
    (hlog.const_mul (excess r v)).sub (hw.mul_const (v * Real.log v))
  have hdpos : 0 < excess r v * 1 - (1 + r) * (v * Real.log v) := by
    unfold excess
    linarith only [hneg]
  have hs := ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).1).eventually
    (eventually_gt_nhds hdpos)
  have hC : 0 < C := zero_lt_one.trans (hv.trans hc)
  have hnear : ∀ᶠ u in 𝓝[<] (1 : ℝ), 0 < u ∧ v / C < u :=
    ((eventually_gt_nhds zero_lt_one).and
      (eventually_gt_nhds ((div_lt_one hC).mpr hc))).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ u in 𝓝[<] (1 : ℝ), u < 1 := self_mem_nhdsWithin
  obtain ⟨u, ⟨hu, hcu⟩, hu1, hsu⟩ := (hnear.and (hlt.and hs)).exists
  refine ⟨u, hu, hu1, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_lt_iff₀ hC).mp hcu
  · have h := mul_neg_of_pos_of_neg hsu (sub_neg.mpr hu1)
    rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hu1.ne)] at h
    have hf : f 1 = 0 := by simp only [f, excess, Real.log_one, Real.one_rpow]; ring
    rw [hf, sub_zero] at h
    exact h

private lemma pow_deriv_one (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun p : ℝ => x ^ p) (x * Real.log x) 1 := by
  simpa only [mul_one, one_mul, Real.rpow_one, mul_comm] using
    (hasDerivAt_id' (1 : ℝ)).const_rpow hx

/-- Move the exponent slightly to the right of 1. -/
private lemma pick_power (r u v w : ℝ) (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (hneg : (1-w) * (u * Real.log u) + w * (v * Real.log v) < 0) :
    ∃ p : ℝ, 1 < p ∧ p < r ∧ (1-w)*u^p + w*v^p < (1-w)*u + w*v := by
  let f := fun p : ℝ => (1-w)*u^p + w*v^p
  have hd : HasDerivAt f ((1-w) * (u * Real.log u) + w * (v * Real.log v)) 1 :=
    ((pow_deriv_one u hu).const_mul (1-w)).add ((pow_deriv_one v hv).const_mul w)
  have hs := ((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).eventually
    (eventually_lt_nhds hneg)
  have hp : ∀ᶠ p in 𝓝[>] (1 : ℝ), 1 < p := self_mem_nhdsWithin
  have hrp : ∀ᶠ p in 𝓝[>] (1 : ℝ), p < r :=
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨p, hp1, hpr, hsp⟩ := (hp.and (hrp.and hs)).exists
  refine ⟨p, hp1, hpr, ?_⟩
  have h := mul_neg_of_neg_of_pos hsp (sub_pos.mpr hp1)
  rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hp1.ne')] at h
  simpa only [f, Real.rpow_one] using sub_neg.mp h

theorem two_atoms (r C v : ℝ) (hr : 1 < r) (hv : 1 < v) (hc : v < C)
    (hneg : (1 + r) * v * Real.log v - v - v ^ r + 2 < 0) :
    ∃ u w p : ℝ, 0 < u ∧ u < 1 ∧ v < C * u ∧
      0 < w ∧ w < 1 ∧ 1 < p ∧ p < r ∧
      ((1-w)*u + w*v) + ((1-w)*u^r + w*v^r) = 2 ∧
      (1-w)*u^p + w*v^p < (1-w)*u + w*v := by
  obtain ⟨u, hu, hu1, hcu, hdiff⟩ := pick_lower r C v hv hc hneg
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hA : excess r u < 0 := by
    unfold excess
    linarith only [hu1, Real.rpow_lt_one hu.le hu1 hr0]
  have hB : 0 < excess r v := by
    unfold excess
    linarith only [hv, Real.one_lt_rpow hv hr0]
  let D := excess r v - excess r u
  have hD : 0 < D := sub_pos.mpr (hA.trans hB)
  let w := -excess r u / D
  have hw0 : 0 < w := div_pos (neg_pos.mpr hA) hD
  have hw1 : w < 1 := (div_lt_one hD).mpr (by dsimp [D]; linarith only [hB])
  have hwD : w * D = -excess r u := div_mul_cancel₀ _ hD.ne'
  have hder : (1-w) * (u * Real.log u) + w * (v * Real.log v) < 0 := by
    have heq : ((1-w) * (u * Real.log u) + w * (v * Real.log v)) * D =
        excess r v * (u * Real.log u) - excess r u * (v * Real.log v) := by
      calc
        _ = (D - w * D) * (u * Real.log u) + (w * D) * (v * Real.log v) := by ring
        _ = _ := by rw [hwD]; dsimp [D]; ring
    by_contra h
    have hnon := mul_nonneg (le_of_not_gt h) hD.le
    rw [heq] at hnon
    exact hdiff.not_ge hnon
  obtain ⟨p, hp, hpr, hlt⟩ := pick_power r u v w hr hu (zero_lt_one.trans hv) hder
  refine ⟨u, w, p, hu, hu1, hcu, hw0, hw1, hp, hpr, ?_, hlt⟩
  dsimp only [D, excess] at hwD
  linarith only [hwD]

end LogMoment
