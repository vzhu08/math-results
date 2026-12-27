import AstraLive.LocalContact
import AstraLive.LocalInterval
import AstraLive.LocalIsolation
import AstraLive.LocalMotion
import AstraLive.LocalRescale

theorem RigidTrominoes.isolation {ι : Type} [Fintype ι]
    (cells : ι → Finset (ℤ × ℤ)) (pinned : ι → Prop)
    (hcone : ∀ u v w : ι → ℝ,
      (∀ i, pinned i → u i = 0 ∧ v i = 0 ∧ w i = 0) →
      (∀ i j, i ≠ j → ∀ p ∈ cells i, ∀ q ∈ cells j, ∀ t : ℝ, t = 0 ∨ t = 1 →
        (q.1 = p.1 + 1 → q.2 = p.2 →
          u i - w i * ((p.2 : ℝ) + t) ≤ u j - w j * ((p.2 : ℝ) + t)) ∧
        (q.2 = p.2 + 1 → q.1 = p.1 →
          v i + w i * ((p.1 : ℝ) + t) ≤ v j + w j * ((p.1 : ℝ) + t))) →
      ∀ i, u i = 0 ∧ v i = 0 ∧ w i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v c s : ι → ℝ,
      (∀ i, c i ^ 2 + s i ^ 2 = 1) →
      (∀ i, pinned i → u i = 0 ∧ v i = 0 ∧ c i = 1 ∧ s i = 0) →
      (∀ i, |u i| < ε ∧ |v i| < ε ∧ |c i - 1| < ε ∧ |s i| < ε) →
      (let inside := fun (i : ι) (p : ℤ × ℤ) (x y : ℝ) =>
        let a := c i * (x - u i) + s i * (y - v i) - (p.1 : ℝ)
        let b := c i * (y - v i) - s i * (x - u i) - (p.2 : ℝ)
        0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1
       ∀ i j, i ≠ j → ∀ p ∈ cells i, ∀ q ∈ cells j,
         ∀ x y : ℝ, inside i p x y → ¬ inside j q x y) →
      ∀ i, u i = 0 ∧ v i = 0 ∧ c i = 1 ∧ s i = 0 := by
  exact RigidTrominoes.localIsolation cells pinned hcone
