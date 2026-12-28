import AstraLive.OscApply
import AstraLive.OscZero
import AstraLive.OscMatrix

open NonnegativeControl

theorem NonnegativeControl.common_support_bound
    (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    let flow := fun (s : ℝ) (i j : Fin n) =>
      ∑' k : ℕ, (s ^ k * (A ^ k) i j) / (Nat.factorial k : ℝ)
    let E := fun (s : ℝ) => Matrix.of (flow s)
    let eigen := fun (z : ℂ) =>
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n,
        (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i
    let Ω := sSup {b : ℝ | ∃ z : ℂ, eigen z ∧ b = |z.im|}
    let bounded := fun (S : ℝ) (μ : MeasureTheory.Measure ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
        μ = (MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity
          (fun s => ENNReal.ofReal (g s))
    ∀ B : Fin n → ℝ, LinearIndependent ℝ (fun j : Fin n => (A ^ j.val).mulVec B) →
      let V := Fin n → ℝ
      let curve := fun s => (E s).mulVec B
      let feasible := fun (x y : V) (S : ℝ) (μ : MeasureTheory.Measure ℝ) =>
        0 ≤ S ∧ MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 ∧
        ∀ i : Fin n, y i = (E S).mulVec x i + ∫ s, curve s i ∂μ
      let times := fun (x y : V) => {S : ℝ | ∃ μ, feasible x y S μ}
      let ordinary := fun (x y : V) => {S : ℝ | ∃ μ, feasible x y S μ ∧ bounded S μ}
      let covers := fun (x y : V) (T : ℝ) (D : Finset ℝ) =>
        (↑D : Set ℝ) ⊆ Set.Icc 0 T ∧
        ∀ μ, feasible x y T μ → μ (↑D : Set ℝ)ᶜ = 0
      ∀ (x y : V) (T : ℝ), 0 < T → T ∈ times x y →
        (IsGLB (times x y) T ∨ IsGLB (ordinary x y) T) →
        ∃ D : Finset ℝ, covers x y T D ∧
          2 * (D.card : ℝ) ≤ (n : ℝ) + 1 + Ω * T / Real.pi := by
  intro flow E eigen Ω bounded B hB
  obtain ⟨hc,hs,ha,L,hlen,hp,hΩ,hr⟩ := matrix_facts hn A B hB
  refine apply_bound n hn A B hB hc hs ha ?_
  intro p T ht hne hpos D hd
  let f := fun s => p ((eflow A s).mulVec B)
  have hf : AnalyticOnNhd ℝ f Set.univ := fun s h => (p.analyticAt _).comp (ha s h)
  have hshift (ε τ σ δ : ℝ) :
      annih (L.map fun a => Complex.exp (δ * a))
        (fun j => ((f ((j:ℝ)*δ+σ) - ε*f ((j:ℝ)*δ+σ+τ) : ℝ) : ℂ)) := by
    let v := (eflow A σ).mulVec B - ε • (eflow A (σ+τ)).mulVec B
    have he (s : ℝ) : f (s+σ) - ε * f (s+σ+τ) = p ((eflow A s).mulVec v) := by
      unfold f v
      rw [add_assoc, eflow_add A s σ, eflow_add A s (σ+τ), ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub,
        map_smul,smul_eq_mul]
    simp_rw [he]
    exact hr p v δ
  have result := count_zeros ht hp hΩ hf hne hpos hshift D hd
  rw [hlen] at result
  exact result
