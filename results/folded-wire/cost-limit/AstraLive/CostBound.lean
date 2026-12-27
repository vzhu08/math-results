import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

theorem FoldedWire.costBound
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (g D : X → ℝ) (hg : Continuous g) (hD : Continuous D)
    (ρ : ℝ) (feasible : ∃ x, D x ≤ ρ)
    (cost err : ℕ → ℝ)
    (small : Filter.Tendsto err Filter.atTop (nhds 0))
    (necessary : ∀ x, D x ≤ ρ → ∀ a : ℝ, a < g x →
      ∃ N : ℕ, ∀ n, N ≤ n → a ≤ cost n)
    (sufficient : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      ∃ x, D x ≤ ρ + err n ∧ cost n ≤ g x + ε) :
    ∃ x, D x ≤ ρ ∧ (∀ y, D y ≤ ρ → g y ≤ g x) ∧
      Filter.Tendsto cost Filter.atTop (nhds (g x)) := by
  have hc : IsCompact {x | D x ≤ ρ} := (isClosed_le hD continuous_const).isCompact
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn feasible hg.continuousOn
  refine ⟨x, hx, fun y hy => hmax hy, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨b, hab, hbx⟩ := exists_between ha
    obtain ⟨N, hN⟩ := necessary x hx b hbx
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => hab.trans_le (hN n hn)⟩
  · intro a ha
    obtain ⟨b, hxb, hba⟩ := exists_between ha
    -- Above b, the minimum divergence exceeds ρ by a fixed positive gap.
    have gap : ∀ᶠ n in Filter.atTop, ∀ y, D y ≤ ρ + err n → g y < b := by
      by_cases h : {y | b ≤ g y}.Nonempty
      · have hk : IsCompact {y | b ≤ g y} := (isClosed_le continuous_const hg).isCompact
        obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn h hD.continuousOn
        have hz' : ρ < D z := lt_of_not_ge fun he => hxb.not_ge (le_trans hz (hmax he))
        filter_upwards [small.eventually (gt_mem_nhds (sub_pos.mpr hz'))] with n hn
        intro y hy
        apply lt_of_not_ge
        intro hby
        exact (lt_sub_iff_add_lt'.mp hn).not_ge ((hmin hby).trans hy)
      · exact Filter.Eventually.of_forall fun _ y _ => lt_of_not_ge fun hy => h ⟨y, hy⟩
    obtain ⟨N, hN⟩ := sufficient (a - b) (sub_pos.mpr hba)
    filter_upwards [gap, Filter.eventually_ge_atTop N] with n hn hn'
    obtain ⟨y, hy, hcost⟩ := hN n hn'
    exact hcost.trans_lt (by simpa using add_lt_add_left (hn y hy) (a - b))
