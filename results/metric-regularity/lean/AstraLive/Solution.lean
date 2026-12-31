import AstraLive.Lower
import AstraLive.Hole
import AstraLive.Glue

theorem AstraLive.sharpRegularity
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (F : X → Set Y) (x₀ : X) (y₀ : Y) (h₀ : y₀ ∈ F x₀)
    (hc : ∃ d : ℝ, 0 < d ∧ IsClosed {p : X × Y |
      dist p.1 x₀ ≤ d ∧ dist p.2 y₀ ≤ d ∧ p.2 ∈ F p.1})
    (ρ : ℝ) (hρ : 0 < ρ) :
    let lifts := fun (f : X → Y) (a : ℝ) =>
      ∃ d : ℝ, 0 < d ∧ ∀ (x : X) (b : Y), dist x x₀ < d → dist b y₀ < d →
        ∀ y ∈ F x, ∀ R : ℝ, 0 < R → dist b (y + f x) < a * R →
          ∃ z : X, dist z x < R ∧ b - f z ∈ F z
    let exactRate := fun (f : X → Y) (s : ℝ) =>
      (∀ a : ℝ, 0 < a → a < s → lifts f a) ∧ (∀ a : ℝ, s < a → ¬ lifts f a)
    exactRate 0 ρ →
      ∃ g : X → Y, g x₀ = 0 ∧ (∀ x z : X, dist (g x) (g z) ≤ dist x z) ∧
        (∀ l : ℝ, 0 ≤ l → l < 1 → ∀ d : ℝ, 0 < d →
          ∃ x z : X, dist x x₀ < d ∧ dist z x₀ < d ∧ l * dist x z < dist (g x) (g z)) ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ ρ → exactRate (fun x => t • g x) (ρ - t) := by
  intro lifts exactRate h
  change Sharp.Rate F x₀ y₀ 0 ρ at h
  obtain ⟨g, hbase, hLip, hu⟩ :=
    Sharp.upper F x₀ y₀ ρ hρ (Sharp.hole F x₀ y₀ h₀ ρ hρ h)
  have scale (t : ℝ) (ht : 0 ≤ t) (x z : X) :
      dist (t • g x) (t • g z) = t * dist (g x) (g z) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      dist_eq_norm]
  refine ⟨g, hbase, hLip, ?_, ?_⟩
  · intro l hl hl1 d hd
    by_contra hnone
    have hloc (x z : X) (hx : dist x x₀ < d) (hz : dist z x₀ < d) :
        dist (g x) (g z) ≤ l * dist x z :=
      le_of_not_gt (fun v => hnone ⟨x, z, hx, hz, v⟩)
    have hlt : 0 < ρ - ρ * l := sub_pos.mpr (mul_lt_of_lt_one_right hρ hl1)
    obtain ⟨a, ha, ha'⟩ := exists_between hlt
    apply hu ρ hρ.le le_rfl a (by simpa using ha)
    refine Sharp.lower F x₀ y₀ h₀ hc ρ hρ h (fun x => ρ • g x)
      (by simp [hbase]) (ρ * l) (mul_nonneg hρ.le hl) ⟨d, hd, ?_⟩ a ha ha'
    intro x z hx hz
    rw [scale ρ hρ.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hloc x z hx hz) hρ.le
  · intro t ht htρ
    refine ⟨?_, hu t ht htρ⟩
    intro a ha ha'
    refine Sharp.lower F x₀ y₀ h₀ hc ρ hρ h (fun x => t • g x)
      (by simp [hbase]) t ht ⟨1, zero_lt_one, ?_⟩ a ha ha'
    intro x z _ _
    rw [scale t ht]
    exact mul_le_mul_of_nonneg_left (hLip x z) ht
