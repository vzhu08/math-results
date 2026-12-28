import AstraLive.GrowthSelect
import AstraLive.GrowthSites
import AstraLive.GrowthUpper

open NonnegativeControl
open scoped Matrix.Norms.Operator

theorem NonnegativeControl.impulse_bounds
    (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    let flow := fun (s : ℝ) (i j : Fin n) =>
      ∑' k : ℕ, (s ^ k * (A ^ k) i j) / (Nat.factorial k : ℝ)
    let E := fun (s : ℝ) => Matrix.of (flow s)
    let eigen := fun (z : ℂ) =>
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n,
        (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i
    let Ω := sSup {b : ℝ | ∃ z : ℂ, eigen z ∧ b = |z.im|}
    let W₀ := sSup {b : ℝ | b = 0 ∨ (0 < b ∧
      ∃ a : ℝ, eigen a ∧ eigen (a + b * Complex.I))}
    let periodic := ∃ P : ℝ, 0 < P ∧ E P = 1
    let bounded := fun (S : ℝ) (μ : MeasureTheory.Measure ℝ) =>
      ∃ g : ℝ → ℝ, Measurable g ∧ (∃ M : ℝ, ∀ s, 0 ≤ g s ∧ g s ≤ M) ∧
        μ = (MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity
          (fun s => ENNReal.ofReal (g s))
    ∃ W C : ℝ, ((periodic ∧ W = 0) ∨ (¬ periodic ∧ W = W₀)) ∧ 0 ≤ C ∧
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
      (∀ (x y : V) (T : ℝ), 0 < T → T ∈ times x y →
        (IsGLB (times x y) T ∨ IsGLB (ordinary x y) T) →
        ∃ D : Finset ℝ, covers x y T D ∧
          2 * (D.card : ℝ) ≤ (n : ℝ) + 1 + Ω * T / Real.pi ∧
          (D.card : ℝ) ≤ W * T / (2 * Real.pi) + C) ∧
      (0 < W → ∀ T : ℝ, 0 < T →
        ∃ (x y : V) (D : Finset ℝ),
          IsGLB (times x y) T ∧ IsGLB (ordinary x y) T ∧
          (A.det ≠ 0 → A.mulVec y + B = 0) ∧
          covers x y T D ∧
          (D.card : ℝ) - 1 ≤ W * T / (2 * Real.pi) ∧
          W * T / (2 * Real.pi) < (D.card : ℝ) ∧
          (∃ μ, feasible x y T μ ∧ ∀ s ∈ D, 0 < μ {s}) ∧
          let F := {w : (↥D → ℝ) |
            (∀ s, 0 ≤ w s) ∧ y = (E T).mulVec x +
              ∑ s : ↥D, w s • curve s.val}
          let V₀ := Submodule.span ℝ {w : (↥D → ℝ) |
            ∃ u ∈ F, ∃ v ∈ F, w = u - v}
          D.card ≤ n + Module.finrank ℝ ↥V₀) := by
  intro flow E eigen Ω W₀ periodic bounded
  obtain ⟨C,hc,hup⟩ := growth_upper hn A
  refine ⟨width A,C,(width_info A).2,hc,?_⟩
  intro B hb V curve feasible times ordinary covers
  refine ⟨hup B hb,?_⟩
  intro hw T ht
  obtain ⟨D,h0,hD,hlo,hhi⟩ := site_cos hw ht
  obtain ⟨p,a,hh⟩ := growth_witness hn A B hb hw
  have hp : admissible A B T p := by
    constructor
    · intro he
      have hu := hh (Real.pi / width A)
      rw [he, zero_apply, mul_div_cancel₀ _ hw.ne', Real.cos_pi] at hu
      nlinarith [Real.exp_pos (a*(Real.pi/width A))]
    · intro t _
      rw [hh]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
  have hdz (t : ℝ) : t ∈ D ↔ t ∈ Set.Icc 0 T ∧ p (ray A B t) = 0 := by
    rw [hD,hh,mul_eq_zero,or_iff_right (Real.exp_pos _).ne',sub_eq_zero]
    exact and_congr_right fun _ => eq_comm
  have hd (t) (h : t ∈ D) := ((hdz t).mp h).1
  have hz (t) (h : t ∈ D) := ((hdz t).mp h).2
  have he0 : eflow A 0 = 1 := by rw [OscMatrix.flow_exp,zero_smul,NormedSpace.exp_zero]
  have hpb : p B = 0 := by simpa only [ray,he0,Matrix.one_mulVec] using hz 0 h0
  have hper : ¬ periodicFlow A := by
    rcases (width_info A).2 with h|h
    · exact (hw.ne' h.2).elim
    · exact h.1
  obtain ⟨y,hy,hy',hm⟩ := growth_target hn hb ht hper p hp hpb D hz
  let z := ∑ s ∈ D, ray A B s
  let x := ray A (y-z) (-T)
  have he : y = ray A x T + ∑ s ∈ D, ray A B s := by
    change y = ray A (ray A (y-z) (-T)) T + z
    rw [← ray_add,add_neg_cancel,ray,he0,Matrix.one_mulVec,sub_add_cancel]
  have ht' := growth_clocks hn hb ht D hd h0 he hy' (hm x he)
  exact ⟨x,y,D,ht'.1,ht'.2,hy,⟨fun {t} h => hd t h, growth_covers p hp D hdz he⟩,
    hlo,hhi,growth_diracs D ht hd he,growth_rank D he⟩
