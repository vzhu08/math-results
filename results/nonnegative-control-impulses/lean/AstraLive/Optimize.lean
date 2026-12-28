import AstraLive.Support
import AstraLive.Moment
import AstraLive.WaitSmooth

noncomputable section
namespace NonnegativeControl
open MeasureTheory

variable {d N : ℕ} (K : ℕ) (α : Fin d → ℝ)

theorem optima (μ : Measure ℝ) :
    reach (freq K α) (start (freq K α) (horizon N)) (horizon N) μ ↔
      ∃ w ∈ face K α N, μ = atoms w := by
  constructor
  · intro h
    have := h.2.1
    obtain ⟨w,hw,rfl⟩ := supported (forced rfl h)
    exact ⟨w,(endpoint K α w hw).mp h,rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (endpoint K α w hw.1).mpr hw

theorem optimum_times
    (hA : AnalyticOnNhd ℝ (col (freq K α)) Set.univ)
    (hspan : ∀ p : State d →L[ℝ] ℝ, (∀ s, p (col (freq K α) s) = 0) → p = 0)
    (hf : (face K α N).Nonempty) :
    let x := start (freq K α) (horizon N)
    IsGLB {S : ℝ | ∃ μ, reach (freq K α) x S μ} (horizon N) ∧
    IsGLB {S : ℝ | ∃ μ, reach (freq K α) x S μ ∧ regular S μ} (horizon N) ∧
    (∀ μ, reach (freq K α) x (horizon N) μ → ¬ regular (horizon N) μ) := by
  intro x
  obtain ⟨w,hw⟩ := hf
  have h := (endpoint K α w hw.1).mpr hw
  have he := h.2.2.2
  rw [atoms_integral hw.1] at he
  have post (S : ℝ) (hs : horizon N < S) :
      ∃ μ, reach (freq K α) x S μ ∧ regular S μ := by
    obtain ⟨μ,hg,hv⟩ := later hA hspan h.1 hs (@site N)
      (fun i => Set.Ioo_subset_Icc_self (site_in i)) (mass · w) (mass_nonneg hw.1) he
    exact ⟨μ,⟨h.1.trans hs.le, (regular_finite hg).1, (regular_finite hg).2, hv⟩,hg⟩
  refine ⟨lower_glb ?_ ?_,lower_glb ?_ post,?_⟩
  · rintro S ⟨μ,hμ⟩
    exact earliest rfl hμ
  · intro S hS
    obtain ⟨μ,hμ,_⟩ := post S hS
    exact ⟨μ,hμ⟩
  · rintro S ⟨μ,hμ,_⟩
    exact earliest rfl hμ
  · intro μ hμ
    obtain ⟨v,hv,rfl⟩ := (optima K α μ).mp hμ
    exact singular hv.1 hv.2.1

theorem stable (β : Option (Fin d) → ℝ) (c : ℝ) :
    let A := fun v : State d => (-v.1, fun j => eig β j * v.2 j)
    A (c • goal β) + c • ((1,fun _ => 1) : State d) = 0 := by
  intro A
  apply Prod.ext
  · simp [A,goal]
  funext j
  simp only [A,goal,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
    Complex.real_smul,Prod.snd_zero,Pi.zero_apply]
  have hne := eig_ne β j
  field_simp
  ring

theorem separate_target (β : Option (Fin d) → ℝ) (N : ℕ) :
    start β (horizon N) ≠ goal β := by
  intro h
  have he := congrArg Prod.fst h
  exact (factor_gt N).ne' (by simpa [start,goal] using he)

theorem unique_weights :
    Function.Injective (fun w : ↥(face K α N) => atoms w.val) := by
  intro u v h
  exact Subtype.ext (atoms_inj u.property.1 v.property.1 h)

end NonnegativeControl
