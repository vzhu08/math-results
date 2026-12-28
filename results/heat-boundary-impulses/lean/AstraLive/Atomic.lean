import AstraLive.Threshold
import AstraLive.Terminal
import AstraLive.Analytic
import AstraLive.Concentration
import AstraLive.Atoms

open HeatBoundary in
theorem HeatBoundary.every_minimizer_atomic
    (c : ℝ) (hc : 0 < c) (y : ℝ → ℝ)
    (hy : MeasureTheory.MemLp y 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hne : ¬ Filter.Eventually (fun x => y x = c)
      (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    let ω := fun n : ℕ => (n : ℝ) * Real.pi
    let σ := fun n : ℕ => (-1 : ℝ) ^ (n + 1)
    let b := fun n : ℕ =>
      (∫ x in Set.Ioo (0 : ℝ) 1, y x * Real.sin (ω n * x)) / ω n
    let feasible := fun (S : ℝ) (μ : Bool → MeasureTheory.Measure ℝ) =>
      (∀ i, MeasureTheory.IsFiniteMeasure (μ i) ∧
        μ i (Set.Icc 0 S)ᶜ = 0) ∧
      ∀ n : ℕ, 0 < n →
        (∫ s, Real.exp (-(ω n ^ 2) * s) ∂(μ false)) +
        σ n * (∫ s, Real.exp (-(ω n ^ 2) * s) ∂(μ true)) =
        (1 + σ n) * c / (ω n ^ 2) - b n * Real.exp (-(ω n ^ 2) * S)
    let times := {S : ℝ | 0 < S ∧ ∃ μ, feasible S μ ∧
      ∀ i, MeasureTheory.Measure.AbsolutelyContinuous (μ i) MeasureTheory.volume}
    ∃ T : ℝ, 0 < T ∧ IsGLB times T ∧ (∃ μ, feasible T μ) ∧
      (∀ S : ℝ, 0 < S → S < T → ¬ ∃ μ, feasible S μ) ∧
      ∃ Q : Bool → ℝ → ℝ,
        (∀ i, AnalyticOnNhd ℝ (Q i) (Set.Ioi 0) ∧
          (∃ s : ℝ, 0 < s ∧ Q i s ≠ 0) ∧
          ∀ s ∈ Set.Ioc 0 T, 0 ≤ Q i s) ∧
        ∀ μ, feasible T μ → ∀ i,
          μ i {s : ℝ | s ∈ Set.Ioc 0 T ∧ Q i s = 0}ᶜ = 0 ∧
          (∀ ε : ℝ, 0 < ε → {s : ℝ | ε ≤ s ∧ μ i {s} ≠ 0}.Finite) ∧
          {s : ℝ | μ i {s} ≠ 0}.Infinite ∧
          Filter.Tendsto (fun h : ℝ => (μ i (Set.Icc 0 h)).toReal / h)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  obtain ⟨hb, hne'⟩ := data hy hne
  obtain ⟨T, hT, hglb, hex, hmin, hd⟩ := threshold hc hb hne'
  obtain ⟨B, hB, hp⟩ := probe_bound (T/2) (half_pos hT)
  obtain ⟨q, S, r, H⟩ := Sep.extract hT hB hp hd
  obtain ⟨_, _, hr⟩ := DomAux.rhs_bound hc hb
  have ha := poly_analytic hB H.bd (H.not_zero hc hr)
  refine ⟨T, hT, hglb, hex, hmin, poly q, fun i => ⟨(ha i).1, (ha i).2, H.nonneg i⟩, ?_⟩
  intro μ hf i
  have law := terminal_law hc _ hb hT hf
  have hm : ∀ j, MeasureTheory.IsFiniteMeasure (μ j) := fun j => (hf.1 j).1
  have hz := H.support hb hf (fun j => no_mass_zero (law j)) i
  have ha' := atoms_of_certificate (ha i).1 (ha i).2 hz hc (law i)
  exact ⟨hz, ha'.1, ha'.2, law i⟩
