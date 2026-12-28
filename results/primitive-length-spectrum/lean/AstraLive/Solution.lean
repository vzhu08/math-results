import AstraLive.Diagonal
import AstraLive.Compact
import AstraLive.SumRays
import AstraLive.Ray

theorem SpectralGeometry.primitiveLengthLocalAndSufficient :
    let M := Matrix (Fin 2) (Fin 2) ℝ
    let surface := fun G : Set M =>
      (1 : M) ∈ G ∧ (-1 : M) ∈ G ∧
      (∀ a ∈ G, Matrix.det a = 1) ∧
      (∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) ∧
      (∀ a ∈ G, ∃ b ∈ G, a * b = 1 ∧ b * a = 1) ∧
      (∀ a ∈ G, a ≠ 1 → a ≠ -1 → 2 < |(a 0 0 + a 1 1)|) ∧
      IsClosed G ∧
      (∀ a ∈ G, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ∩ G = {a}) ∧
      (∃ K : Set M, IsCompact K ∧ (∀ k ∈ K, Matrix.det k = 1) ∧
        ∀ x : M, Matrix.det x = 1 → ∃ a ∈ G, ∃ k ∈ K, x = a * k)
    let classes := fun (G : Set M) (l : ℝ) =>
      {S : Set M | ∃ a ∈ G,
        2 < (a 0 0 + a 1 1) ∧ (a 0 0 + a 1 1) = 2 * Real.cosh (l / 2) ∧ 0 < l ∧
        (∀ b ∈ G, ∀ n : ℕ, 2 ≤ n → b ^ n ≠ a ∧ b ^ n ≠ -a) ∧
        S = {x : M | ∃ b ∈ G, b * a = x * b}}
    let mult := fun (G : Set M) (l : ℝ) => Set.ncard (classes G l)
    let D := fun (G H : Set M) (T : ℝ) =>
      ∑' l : ℝ, if l ≤ T then |(mult G l : ℝ) - (mult H l : ℝ)| else (0 : ℝ)
    let critical := fun (G H : Set M) =>
      ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 0 < T₀ ∧
        ∀ T : ℝ, T₀ ≤ T → D G H T ≤ C * Real.exp (T / 2) / T
    let reciprocal := fun (h : ℝ) =>
      ∃ N : ℕ, 0 < N ∧ ∃ p : Polynomial ℤ, p.Monic ∧
        let a : ℂ := ↑(Real.exp ((N : ℝ) * h))
        Polynomial.aeval a p = 0 ∧ Polynomial.aeval a⁻¹ p = 0 ∧
          ∀ z : ℂ, Polynomial.aeval z p = 0 → z = a ∨ z = a⁻¹ ∨ ‖z‖ = 1
    (∀ G : Set M, surface G →
      (∀ l : ℝ, (classes G l).Finite) ∧
      (∀ T : ℝ, {l : ℝ | l ≤ T ∧ mult G l ≠ 0}.Finite)) ∧
    (∀ G H : Set M, surface G → surface H →
      (
        ∃ m : ℕ, ∃ h : Fin m → ℝ,
          (∀ i, 0 < h i ∧ reciprocal (h i)) ∧
          (∀ i j, ∀ n k : ℕ, 0 < n → 0 < k →
            (n : ℝ) * h i = (k : ℝ) * h j → i = j) ∧
          (∀ l : ℝ, mult G l ≠ mult H l →
            ∃ i : Fin m, ∃ n : ℕ, 0 < n ∧ l = (n : ℝ) * h i) ∧
          (∀ i : Fin m, ∃ r : ℕ, ∃ c : Fin r → ℤ, ∃ z : Fin r → ℂ,
            (∀ j, ‖z j‖ = 1) ∧ ∀ n : ℕ, 0 < n →
              (∑ k ∈ n.divisors, (k : ℂ) *
                ((mult G ((k : ℝ) * h i) : ℂ) - (mult H ((k : ℝ) * h i) : ℂ))) =
              (↑(Real.exp ((n : ℝ) * h i / 2)) - ↑(Real.exp (-((n : ℝ) * h i / 2))) : ℂ) *
                ∑ j : Fin r, (c j : ℂ) * z j ^ n)) → critical G H) := by
  intro M surface classes mult D critical reciprocal
  refine ⟨SpectralGeometry.Compact SpectralGeometry.Diagonal, ?_⟩
  intro G H _ _ hh
  obtain ⟨m, h, hp, hsep, hs, he⟩ := hh
  let f := fun l => (mult G l : ℝ) - (mult H l : ℝ)
  apply SpectralGeometry.sum_rays h (fun i => (hp i).1) hsep f
  · intro l hl
    exact hs l (by intro e; apply hl; simp [f, e])
  · intro i
    apply SpectralGeometry.Ray (h i) (hp i).1 (fun n => f ((n : ℝ) * h i))
    obtain ⟨r, c, z, hz, heq⟩ := he i
    refine ⟨r, c, z, hz, ?_⟩
    intro n hn
    simpa only [f, Complex.ofReal_sub, Complex.ofReal_natCast] using heq n hn
