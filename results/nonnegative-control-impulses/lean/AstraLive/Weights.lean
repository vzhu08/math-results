import AstraLive.WeightBounds

namespace NonnegativeControl

theorem weights
    (d : ℕ) (α : Fin d → ℝ) (hinj : Function.Injective α)
    (ha : ∀ j, 1 / 4 < α j ∧ α j < 1 / 2) :
    let ρ := 3 - 2 * Real.sqrt 2
    let phase := fun (u : ℝ) => Complex.exp (u * Complex.I)
    let z := fun j => phase (2 * Real.pi * α j)
    ∃ K₀ : ℕ, 0 < K₀ ∧
    ((d = 1 ∧ ∀ j, z j = (-3 + 4 * Complex.I) / 5) → K₀ ≤ 100) ∧
    ∀ K : ℕ, K₀ ≤ K →
      let β := fun j : Option (Fin d) => Option.elim j (1 : ℝ) (fun i => K + α i)
      ∀ N : ℕ, 2*d ≤ N →
        let T := (2 * (N : ℝ) + 1) * Real.pi
        let b := fun j =>
          (1 - ρ * phase (β (some j) * T)) * phase (-β (some j) * Real.pi / 4) /
            ((1 - (ρ : ℂ)) * (1 - β (some j) * Complex.I))
        let F := {w : Fin (N+1) → ℝ |
          (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
          ∀ j, (∑ k, (w k : ℂ) * z j ^ k.val) = b j}
        let V₀ := Submodule.span ℝ {w : Fin (N+1) → ℝ |
          ∃ u ∈ F, ∃ v ∈ F, w = u - v}
        (∃ w ∈ F, ∀ k, 0 < w k) ∧
        Module.finrank ℝ ↥V₀ = N - 2*d := by
  intro ρ phase z
  have hz : WAux.Circle z := WAux.of_angles α hinj ha
  obtain ⟨K₀, hk, h100, hs⟩ := WAux.threshold hz
  refine ⟨K₀, hk, h100, ?_⟩
  intro K hK β N hN T b F V₀
  have hp := hs K hK N hN b (fun j => WAux.moment_bound (hk.trans_le hK)
    (u := β (some j)) (by
      change (K : ℝ) ≤ K + α j
      linarith [(ha j).1]) T)
  refine ⟨?_, WAux.dimension hz hN hp⟩
  obtain ⟨w, hw, hm⟩ := hp
  exact ⟨w, ⟨fun k => (hw k).le, WAux.moment_eq.mp hm⟩, hw⟩

end NonnegativeControl
