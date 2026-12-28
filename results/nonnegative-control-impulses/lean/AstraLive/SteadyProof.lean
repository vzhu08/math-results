import AstraLive.Optimize
import AstraLive.Kalman
import AstraLive.Weights
import AstraLive.TwoSites

open NonnegativeControl

theorem NonnegativeControl.steady_nonuniqueness
    (d : ℕ) (α : Fin d → ℝ) (hinj : Function.Injective α)
    (ha : ∀ j, 1 / 4 < α j ∧ α j < 1 / 2)
    (hirr : 0 < d → ∃ j, Irrational (α j)) :
    let V := ℝ × (Option (Fin d) → ℂ)
    let B : V := (1, fun _ => 1)
    let ρ := 3 - 2 * Real.sqrt 2
    let phase := fun (u : ℝ) => Complex.exp (u * Complex.I)
    let z := fun j => phase (2 * Real.pi * α j)
    let bounded := fun (S : ℝ) (μ : MeasureTheory.Measure ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
        μ = (MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity
          (fun s => ENNReal.ofReal (g s))
    ∃ K₀ : ℕ, 0 < K₀ ∧
    ((d = 1 ∧ ∀ j, z j = (-3 + 4 * Complex.I) / 5) → K₀ ≤ 100) ∧
    ∀ K : ℕ, K₀ ≤ K →
      let β := fun j : Option (Fin d) => Option.elim j (1 : ℝ) (fun i => K + α i)
      let eig := fun j => (-1 : ℂ) + β j * Complex.I
      let A := fun v : V => (-v.1, fun j => eig j * v.2 j)
      let E := fun (s : ℝ) (v : V) =>
        (Real.exp (-s) * v.1, fun j => Complex.exp (s * eig j) * v.2 j)
      let curve := fun s => E s B
      let y : V := (1, fun j => -1 / eig j)
      let feasible := fun (x : V) (S : ℝ) (μ : MeasureTheory.Measure ℝ) =>
        0 ≤ S ∧ MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 ∧
        y = E S x + ∫ s, curve s ∂μ
      LinearIndependent ℝ (fun j : Fin (3 + 2*d) => A^[j.val] B) ∧
      A y + B = 0 ∧
      (0 < d → ∀ s t c : ℝ, 0 ≤ s → 0 ≤ t → 0 < c → curve s = c • curve t → s = t) ∧
      ∀ N : ℕ, 2*d ≤ N →
        let T := (2 * (N : ℝ) + 1) * Real.pi
        let x : V := (ρ * Real.exp T) • y
        let site := fun k : Fin (N+1) => Real.pi / 4 + 2 * Real.pi * k.val
        let b := fun j =>
          (1 - ρ * phase (β (some j) * T)) * phase (-β (some j) * Real.pi / 4) /
            ((1 - (ρ : ℂ)) * (1 - β (some j) * Complex.I))
        let F := {w : Fin (N+1) → ℝ |
          (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
          ∀ j, (∑ k, (w k : ℂ) * z j ^ k.val) = b j}
        let V₀ := Submodule.span ℝ {w : Fin (N+1) → ℝ |
          ∃ u ∈ F, ∃ v ∈ F, w = u - v}
        let mk := fun w : Fin (N+1) → ℝ =>
          ∑ k, ENNReal.ofReal ((1 - ρ) * Real.exp (site k) * w k) •
            MeasureTheory.Measure.dirac (site k)
        0 < ρ * Real.exp T ∧ x ≠ y ∧ A x + (ρ * Real.exp T) • B = 0 ∧
        IsGLB {S : ℝ | ∃ μ, feasible x S μ} T ∧
        IsGLB {S : ℝ | ∃ μ, feasible x S μ ∧ bounded S μ} T ∧
        (∀ μ, feasible x T μ → ¬ bounded T μ) ∧
        (∀ μ, feasible x T μ ↔ ∃ w ∈ F, μ = mk w) ∧
        Function.Injective (fun w : ↥F => mk w.val) ∧
        (∃ w ∈ F, ∀ k, 0 < w k) ∧
        Module.finrank ℝ ↥V₀ = N - 2*d ∧
        (d = 0 → N = 1 →
          ∃ s t : ℝ, s ∈ Set.Ioo 0 T ∧ t ∈ Set.Ioo 0 T ∧ s ≠ t ∧
            (∃ a b' : ℝ, 0 < a ∧ 0 < b' ∧
              feasible x T (ENNReal.ofReal a • MeasureTheory.Measure.dirac s) ∧
              feasible x T (ENNReal.ofReal b' • MeasureTheory.Measure.dirac t)) ∧
            ∀ p : V →ₗ[ℝ] ℝ, p (curve s) = 0 → p (curve t) = 0) := by
  intro V B ρ ph z bounded
  obtain ⟨k,hk,hs,hw⟩ := weights d α hinj ha
  refine ⟨k,hk,hs,?_⟩
  intro K hK β eig A E curve y feasible
  obtain ⟨hi,hr,han,hspan⟩ := cyclic d α hinj ha hirr K (hk.trans_le hK)
  refine ⟨hi,?_,hr,?_⟩
  · have he := stable (freq K α) 1
    dsimp only at he
    rw [one_smul,one_smul] at he
    exact he
  intro N hN T x sites b F V₀ mk
  obtain ⟨hp,hdim⟩ := hw K hK N hN
  have hn : (face K α N).Nonempty := ⟨hp.choose,hp.choose_spec.1⟩
  obtain ⟨hm,hu,hsing⟩ := optimum_times K α han hspan hn
  refine ⟨zero_lt_one.trans (factor_gt N),separate_target β N,stable β _,
    hm,hu,hsing,optima K α,unique_weights K α,hp,hdim,?_⟩
  intro hd h1
  exact two_sites hd β rfl N h1
