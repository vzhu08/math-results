import AstraLive.OscCone
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace NonnegativeControl
open MeasureTheory

private lemma finite_curve_zeros {f : ℝ → ℝ} (ha : AnalyticOnNhd ℝ f Set.univ)
    (hn : ∃ t, f t ≠ 0) (T : ℝ) :
    {t | t ∈ Set.Icc 0 T ∧ f t = 0}.Finite := by
  by_contra hinf
  obtain ⟨u, -, hu⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    isCompact_Icc (fun _ h => h.1)
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hu
  have hsub : {t | t ∈ Set.Icc 0 T ∧ f t = 0} ⊆ {t | f t = 0} := fun _ h => h.2
  have hzero := ha.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (Set.mem_univ u) (closure_mono (Set.sdiff_subset_sdiff_left hsub) hu)
  obtain ⟨t, ht⟩ := hn
  exact ht (hzero (Set.mem_univ t))

private lemma feasible_integral {n : ℕ} (curve : ℝ → Fin n → ℝ) (hc : Continuous curve)
    {S : ℝ} {μ : Measure ℝ} (hfin : IsFiniteMeasure μ) (hs : μ (Set.Icc 0 S)ᶜ = 0) :
    Integrable curve μ ∧ ∀ i : Fin n, (∫ s, curve s ∂μ) i = ∫ s, curve s i ∂μ := by
  have he : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 S := ae_iff.mpr hs
  have hi : Integrable curve μ := by
    have h : Integrable curve (μ.restrict (Set.Icc 0 S)) := hc.integrableOn_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem he] at h
  exact ⟨hi, fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hi).symm⟩

theorem apply_bound
    (n : ℕ) (_hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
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
    ∀ B : Fin n → ℝ, ∀ _hB : LinearIndependent ℝ (fun j : Fin n => (A ^ j.val).mulVec B),
      ∀ (_hc : ∀ x : Fin n → ℝ, Continuous (fun s => (E s).mulVec x))
        (_hs : ∀ p : (Fin n → ℝ) →L[ℝ] ℝ, (∀ s, p ((E s).mulVec B) = 0) → p = 0)
        (_ha : AnalyticOnNhd ℝ (fun s => (E s).mulVec B) Set.univ)
        (_hb : ∀ (p : (Fin n → ℝ) →L[ℝ] ℝ) (T : ℝ), 0 < T →
          (∃ t, p ((E t).mulVec B) ≠ 0) →
          (∀ t ∈ Set.Icc 0 T, 0 ≤ p ((E t).mulVec B)) →
          ∀ D : Finset ℝ, (∀ t ∈ D, t ∈ Set.Icc 0 T ∧ p ((E t).mulVec B) = 0) →
            2 * (D.card : ℝ) ≤ (n : ℝ) + 1 + Ω * T / Real.pi),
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
  intro flow E eigen Ω bounded B _hB hc hs ha hb V curve feasible times ordinary covers
    x y T hT _htimes hglb
  let z := fun s : ℝ => y - (E s).mulVec x
  have hcurve : Continuous curve := hc B
  have hz : Continuous z := continuous_const.sub (hc x)
  have hearly (S : ℝ) (hS : 0 < S) (hlt : S < T) (g : ℝ → ℝ) (hg : Continuous g)
      (hn : ∀ s, 0 ≤ g s) : z S ≠ ∫ s in Set.Icc 0 S, g s • curve s := by
    intro he
    obtain ⟨μ, hfin, hsup, hbd, hint⟩ := smooth_measure curve hcurve S g hg hn
    have hf : feasible x y S μ := by
      refine ⟨hS.le, hfin, hsup, fun i => ?_⟩
      rw [← (feasible_integral curve hcurve hfin hsup).2 i, ← hint, ← he]
      change y i = (E S).mulVec x i + (y i - (E S).mulVec x i)
      exact (add_sub_cancel _ _).symm
    apply hlt.not_ge
    rcases hglb with h | h
    · exact h.1 (show S ∈ times x y from ⟨μ, hf⟩)
    · exact h.1 (show S ∈ ordinary x y from ⟨μ, hf, hbd⟩)
  obtain ⟨p, hp, hpz, hpc⟩ := boundary curve z hcurve hz hT hearly
  have hn : ∃ t, p (curve t) ≠ 0 := by
    by_contra! h
    exact hp (hs p h)
  have han : AnalyticOnNhd ℝ (p ∘ curve) Set.univ := fun t ht =>
    (p.analyticAt (curve t)).comp (ha t ht)
  have hfin := finite_curve_zeros han hn T
  have hD (s : ℝ) (hs : s ∈ hfin.toFinset) : s ∈ Set.Icc 0 T ∧ p (curve s) = 0 :=
    hfin.mem_toFinset.mp hs
  refine ⟨hfin.toFinset, ⟨fun _ hs => (hD _ hs).1, ?_⟩, hb p T hT hn hpc _ hD⟩
  intro μ hμ
  obtain ⟨-, hμfin, hμsup, he⟩ := hμ
  obtain ⟨hi, hcoord⟩ := feasible_integral curve hcurve hμfin hμsup
  have hvec : z T = ∫ s, curve s ∂μ := by
    funext i
    change y i - (E T).mulVec x i = _
    rw [he i, hcoord]
    exact add_sub_cancel_left _ _
  have hmem : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 T := ae_iff.mpr hμsup
  have hpos : 0 ≤ᵐ[μ] (fun s => p (curve s)) := hmem.mono hpc
  have hint : (∫ s, p (curve s) ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hpos)
    rw [p.integral_comp_comm hi, ← hvec]
    exact hpz
  have hzμ := (integral_eq_zero_iff_of_nonneg_ae hpos (p.integrable_comp hi)).mp hint
  have hall : ∀ᵐ s ∂μ, s ∈ (↑hfin.toFinset : Set ℝ) :=
    (hmem.and hzμ).mono fun _ h => hfin.mem_toFinset.mpr h
  exact ae_iff.mp hall

end NonnegativeControl
