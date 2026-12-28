import AstraLive.Base
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

/-- An analytic certificate valid on the open positive half-line rules out any
accumulation at the initial control time, including at the endpoint T. -/
theorem finite_zeros {Q : ℝ → ℝ} (hQ : AnalyticOnNhd ℝ Q (Ioi 0))
    (hne : ∃ s : ℝ, 0 < s ∧ Q s ≠ 0) {ε T : ℝ} (he : 0 < ε) :
    {s | s ∈ Icc ε T ∧ Q s = 0}.Finite := by
  by_contra hi
  obtain ⟨z, hz, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi
    isCompact_Icc (fun _ hx => hx.1)
  have hf : ∃ᶠ s in 𝓝[≠] z, s ∈ {s | s ∈ Icc ε T ∧ Q s = 0} :=
    frequently_mem_iff_neBot.mpr ha
  obtain ⟨t, ht, hn⟩ := hne
  exact hn (hQ.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioi (he.trans_le hz.1) (hf.mono fun _ h => h.2) ht)

/-- Concentration, local finiteness and positive terminal mass imply infinitely
many atoms. There is no assumption of a discrete measure in this implication. -/
theorem atoms_of_certificate {Q : ℝ → ℝ} {T c : ℝ} {μ : Measure ℝ}
    (hQ : AnalyticOnNhd ℝ Q (Ioi 0)) (hne : ∃ s : ℝ, 0 < s ∧ Q s ≠ 0)
    (hz : μ {s | s ∈ Ioc 0 T ∧ Q s = 0}ᶜ = 0) (hc : 0 < c)
    (hl : Tendsto (fun h : ℝ => (μ (Icc 0 h)).toReal / h) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    (∀ ε : ℝ, 0 < ε → {s : ℝ | ε ≤ s ∧ μ {s} ≠ 0}.Finite) ∧
      {s : ℝ | μ {s} ≠ 0}.Infinite := by
  let Z := {s | s ∈ Ioc 0 T ∧ Q s = 0}
  have hs : ∀ s : ℝ, μ {s} ≠ 0 → s ∈ Z := by
    intro s ha
    by_contra h
    exact ha (measure_mono_null (singleton_subset_iff.mpr h) hz)
  constructor
  · intro ε he
    exact (finite_zeros (T := T) hQ hne he).subset fun s h =>
      ⟨⟨h.1, (hs s h.2).1.2⟩, (hs s h.2).2⟩
  have count : Z.Countable := by
    let E := fun n : ℕ => {s | s ∈ Icc (1 / ((n : ℝ) + 1)) T ∧ Q s = 0}
    have hE : (⋃ n, E n).Countable :=
      countable_iUnion fun n => (finite_zeros hQ hne (by positivity)).countable
    apply hE.mono
    intro s h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h.1.1
    exact mem_iUnion.mpr ⟨n, ⟨hn.le, h.1.2⟩, h.2⟩
  intro hfin
  have avoid : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s ∈ {s : ℝ | μ {s} ≠ 0}, h < s :=
    hfin.eventually_all.mpr fun s h => (gt_mem_nhds (hs s h).1.1).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, hsmall, hpos⟩ := (avoid.and (hl.eventually (lt_mem_nhds hc))).exists
  have hz' : μ (Icc 0 h ∩ Z) = 0 := by
    have hn : (Icc 0 h ∩ Z).Countable := count.mono inter_subset_right
    rw [← Set.biUnion_of_singleton (Icc 0 h ∩ Z), measure_biUnion_null_iff hn]
    intro s hs'
    by_contra hne'
    exact (hsmall s hne').not_ge hs'.1.2
  have hem : μ (Icc 0 h) = 0 := by
    apply measure_mono_null _ (measure_union_null hz' hz)
    intro x hx
    by_cases hx' : x ∈ Z
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr hx'
  simp [hem] at hpos

end HeatBoundary
