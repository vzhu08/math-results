import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

open Filter

theorem FoldedWire.massBound
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (D H L A : X → ℝ) (hD : Continuous D) (hL : Continuous L) (hA : Continuous A)
    (cancel : ∀ x, D x + H x = L x)
    (r : ℝ) (hr : 0 ≤ r) (M : ℕ → Set X)
    (dense : ∀ x, ∃ u : ℕ → X, (∀ n, u n ∈ M n) ∧
      Filter.Tendsto u Filter.atTop (nhds x))
    (score scale err : ℕ → ℝ) (hs : ∀ n, 0 < score n) (hc : ∀ n, 0 < scale n)
    (small : Filter.Tendsto err Filter.atTop (nhds 0))
    (upper : ∀ n, ∃ x, score n ≤ Real.exp (-(scale n) *
      (D x + max 0 (max 0 (H x + A x) - r) - err n)))
    (lower : ∀ n, ∀ x ∈ M n, Real.exp (-(scale n) *
      (D x + max 0 (max 0 (H x + A x) - r) + err n)) ≤ score n) :
    ∃ x, (∀ y, max (D x) (L x + A x - r) ≤ max (D y) (L y + A y - r)) ∧
      Filter.Tendsto (fun n => -Real.log (score n) / scale n)
        Filter.atTop (nhds (max (D x) (L x + A x - r))) := by
  let f : X → ℝ := fun x => max (D x) (L x + A x - r)
  have hcost (x : X) : D x + max 0 (max 0 (H x + A x) - r) = f x := by
    have hmax : max 0 (max 0 (H x + A x) - r) = max 0 (H x + A x - r) := by
      rcases le_total 0 (H x + A x) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr hr),
          max_eq_left (sub_nonpos.mpr (h.trans hr))]
    rw [hmax, add_max, add_zero, ← add_sub_assoc, ← add_assoc, cancel]
  have hcont : Continuous f := hD.max ((hL.add hA).sub continuous_const)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hmin (y) : f x ≤ f y := hx (Set.mem_univ y)
  refine ⟨x, hmin, ?_⟩
  obtain ⟨u, hu, hux⟩ := dense x
  have hlo : Tendsto (fun n => f x - err n) atTop (nhds (f x)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := f x)).sub small
  have hhi : Tendsto (fun n => f (u n) + err n) atTop (nhds (f x)) := by
    simpa only [Function.comp_def, add_zero] using (hcont.continuousAt.tendsto.comp hux).add small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro n
    obtain ⟨y, hy⟩ := upper n
    rw [hcost, ← Real.log_le_iff_le_exp (hs n), neg_mul, mul_comm] at hy
    exact (sub_le_sub (hmin y) (le_refl (err n))).trans
      ((le_div_iff₀ (hc n)).mpr (le_neg.mpr hy))
  · intro n
    have hy := lower n (u n) (hu n)
    rw [hcost, ← Real.le_log_iff_exp_le (hs n), neg_mul, mul_comm] at hy
    exact (div_le_iff₀ (hc n)).mpr (neg_le.mp hy)
