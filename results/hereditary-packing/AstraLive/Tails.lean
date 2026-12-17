import AstraLive.Defs

open Finset Filter Topology
namespace FamilyPacking

variable {K : Type} [RCLike K] {F : Set (Finset ℕ)} {B : Set ℕ} {p q : ℝ}

lemma from_attainment (hF : Family F) (hp : 0 < p) (hq : 0 < q)
    (h : Attains K F B p q) : ∃ w, Good F w ∧ Saturates F B w := by
  classical
  obtain ⟨x, hx, hd⟩ := h
  let w (i : ℕ) := ‖x i‖ ^ p
  have hw (i : ℕ) : 0 ≤ w i := Real.rpow_nonneg (norm_nonneg _) _
  have top (i : ℕ) : w i ≤ 1 := by
    simpa [w] using hx {i} (hF.single i)
  refine ⟨w, ⟨⟨hw, top⟩, hx⟩, ?_⟩
  intro N r hr
  let P (i : ℕ) := i ∈ B ∧ N ≤ i
  let y (i : ℕ) := if P i then (0 : K) else x i
  have hy : Caps F p y 1 := by
    intro s hs
    refine le_trans (sum_le_sum fun i _ => ?_) (hx s hs)
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    simp [y]
    split <;> simp
  have hsum : Summable (B.indicator fun i => ‖y i‖ ^ q) := by
    apply summable_of_ne_finset_zero (s := range N)
    intro i hi
    have hin : N ≤ i := le_of_not_gt (fun h' => hi (mem_range.mpr h'))
    by_cases hb : i ∈ B <;> simp [hb, y, P, hin, Real.zero_rpow hq.ne']
  obtain ⟨s, hs, hlt⟩ := hd y ⟨1, hy⟩ hsum r hr
  refine ⟨s.filter P, hF.lower hs (filter_subset _ _), ?_, ?_⟩
  · exact fun i hi => (mem_filter.mp hi).2
  · rw [sum_filter]
    apply lt_of_lt_of_eq hlt
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B ∧ N ≤ i
    · simp [y, w, P, hi.1, hi.2]
    · simp [y, P, hi, Real.zero_rpow hp.ne']

lemma small_power_sum {y : ℕ → K} {s : Finset ℕ} (hq : 0 < q) (hqp : q ≤ p)
    (hs : ∑ i ∈ s, ‖y i‖ ^ q < 1) :
    ∑ i ∈ s, ‖y i‖ ^ p ≤ ∑ i ∈ s, ‖y i‖ ^ q := by
  refine sum_le_sum fun i hi => ?_
  have hu : ‖y i‖ ^ q < 1 := lt_of_le_of_lt
    (single_le_sum (f := fun j => ‖y j‖ ^ q)
      (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) hi) hs
  rcases (norm_nonneg (y i)).eq_or_lt with h|h
  · rw [← h, Real.zero_rpow hq.ne', Real.zero_rpow (hq.trans_le hqp).ne']
  apply Real.rpow_le_rpow_of_exponent_ge h _ hqp
  by_contra! h'
  exact (Real.one_lt_rpow h' hq).not_ge hu.le

lemma small_tail {y : ℕ → K} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (hy : Summable (B.indicator fun i => ‖y i‖ ^ q))
    {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    ∃ N : ℕ, ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ B ∧ N ≤ i) →
      (∑ i ∈ s, ‖y i‖ ^ p) ^ (1/p) < δ := by
  obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.mp hy (δ ^ p) (Real.rpow_pos_of_pos hd _)
  obtain ⟨N, hN⟩ := t.exists_nat_subset_range
  refine ⟨N, ?_⟩
  intro s hs
  have hst : Disjoint s t := disjoint_left.mpr fun i hi hj =>
    (Nat.not_lt_of_le (hs i hi).2) (mem_range.mp (hN hj))
  have hsum : ∑ i ∈ s, ‖y i‖ ^ q < δ ^ p := by
    have ht' := ht s hst
    rw [Real.norm_eq_abs] at ht'
    refine lt_of_eq_of_lt ?_ ((le_abs_self _).trans_lt ht')
    exact sum_congr rfl fun i hi => (Set.indicator_of_mem (hs i hi).1 (fun j => ‖y j‖ ^ q)).symm
  have ha := small_power_sum hq hqp (hsum.trans (Real.rpow_lt_one hd.le hu hp))
  have hl := Real.rpow_lt_rpow
    (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (ha.trans_lt hsum)
    (one_div_pos.mpr hp)
  rw [one_div, Real.rpow_rpow_inv hd.le hp.ne'] at hl
  simpa only [one_div] using hl

end FamilyPacking
