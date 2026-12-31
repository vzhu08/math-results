import AstraLive.Reduce
import AstraLive.Eventually
import AstraLive.Outer

theorem AstraLive.noFixedStep (h : ℝ) (hh : 0 < h) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 + 2 * (n : ℝ) * h) * (1 - h)^(2*n) ≠ 1 →
      ¬ ∃ (R : ℝ) (c γ : ℕ → ℝ) (w : ℕ → ℕ → ℝ),
        0 < R ∧ (∀ i, 0 ≤ c i) ∧ (∀ i j, 0 ≤ w i j) ∧
        ∀ (x : ℝ) (g f : ℕ → ℝ),
          let X := fun i : ℕ => x - h * ∑ l ∈ Finset.range i, g l
          let I := Finset.range (n+1)
          (∑ j ∈ I, c j * (-2 * f j + 2 * g j * X j - (g j)^2)) +
          (∑ i ∈ I, ∑ j ∈ I, w i j *
              (2 * (f i - f j) - 2 * g j * (X i - X j) - (g i - g j)^2)) +
          (x - ∑ j ∈ I, γ j * g j)^2 + 2 * R * f n = x^2 := by
  change ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 + 2 * (n : ℝ) * h) * (1 - h)^(2*n) ≠ 1 →
      ¬ AstraLive.gradientIdentity n h
  by_cases hs : h < 1
  · refine ⟨1, ?_⟩
    intro n hn _ hid
    obtain ⟨R, c, w, d⟩ := AstraLive.reduceIdentity n h hid
    exact AstraLive.shortSteps d hn hh hs
  by_cases hu : h < 2
  · have hl := le_of_not_gt hs
    obtain ⟨N, hN⟩ := AstraLive.eventualBound h hl hu
    refine ⟨N, ?_⟩
    intro n hn _ hid
    obtain ⟨R, c, w, d⟩ := AstraLive.reduceIdentity n h hid
    exact hN n hn R (c n) (AstraLive.mass n c (fun i => (1-h)^i)) w
      d.rate (d.cp n) (AstraLive.endLe d) d.wp (AstraLive.terminalDiag d)
      (AstraLive.quadTest d) (AstraLive.smallTerminal d hl hu) (AstraLive.cutBound d hl)
  refine ⟨1, ?_⟩
  intro n hn _ hid
  obtain ⟨R, c, w, d⟩ := AstraLive.reduceIdentity n h hid
  exact AstraLive.largeSteps d hn (le_of_not_gt hu)
