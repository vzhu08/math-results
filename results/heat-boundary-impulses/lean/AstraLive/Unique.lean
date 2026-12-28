import AstraLive.Threshold
import AstraLive.Symmetry
import AstraLive.Isolate

open HeatBoundary in
theorem HeatBoundary.unique_minimizer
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
    ∀ T : ℝ, 0 < T → IsGLB times T →
      ∃ μ, feasible T μ ∧ (∀ ν, feasible T ν → ν = μ) ∧
        (Filter.Eventually (fun x => y x = y (1 - x))
          (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) →
          μ false = μ true) := by
  obtain ⟨hb, hne'⟩ := data hy hne
  obtain ⟨T, hT, hglb, ⟨μ, hμ⟩, _, hd⟩ := threshold hc hb hne'
  obtain ⟨B, hB, hp⟩ := probe_bound (T/2) (half_pos hT)
  obtain ⟨q, S, r, H⟩ := Sep.extract hT hB hp hd
  obtain ⟨_, _, hr⟩ := DomAux.rhs_bound hc hb
  have hn := H.not_zero hc hr
  intro ω σ b feasible times U _ hu
  have he : U = T := IsGLB.unique hu hglb
  subst U
  refine ⟨μ, hμ, fun ν hν => Mesh.unique_pair hc hb H hn hν hμ, ?_⟩
  intro hs
  have h := Mesh.unique_pair hc hb H hn hμ (reflect_feasible hy hs μ hμ)
  exact congrFun h false
