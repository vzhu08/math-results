import AstraLive.BandKernel
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open MeasureTheory Set
noncomputable section
namespace AsymmetricFourier.BandAux

section Barycenter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weights (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma compact_weights (n : ℕ) : IsCompact (weights n) := by
  have hc : IsClosed (weights n) :=
    (isClosed_Ici (a := (0 : Fin n → ℝ))).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro i
  change w i ≤ 1
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

/-- Convex combinations of exactly n entries of a compact set. -/
def combos (s : Set V) (n : ℕ) : Set V :=
  (fun p : (Fin n → ℝ) × (Fin n → V) => ∑ i, p.1 i • p.2 i) ''
    (weights n ×ˢ Set.univ.pi (fun _ => s))

lemma compact_combos {s : Set V} (hs : IsCompact s) (n : ℕ) : IsCompact (combos s n) :=
  ((compact_weights n).prod
    (isCompact_univ_pi (fun _ : Fin n => hs))).image (by fun_prop)

variable [FiniteDimensional ℝ V]

/-- Carathéodory bounds the number of terms, so only finitely many compact
parameter spaces are needed, even for the empty set. -/
lemma compact_hull {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s =
      ⋃ n : Fin (Module.finrank ℝ V + 2), combos s n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hm, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      apply Set.mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hcard⟩, (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hm⟩,
          fun i _ => hz ⟨e i, rfl⟩⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hx
      obtain ⟨n, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i trivial) rfl
  rw [he]
  exact isCompact_iUnion (fun _ => compact_combos hs _)


lemma finite_integral {E : Set ℝ} (hE : IsCompact E)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ Eᶜ = 0)
    (F : ℝ → V) (hF : Continuous F) :
    ∃ s : Finset E, ∃ w : E → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧
      ∀ L : V →L[ℝ] ℂ, (∫ x, L (F x) ∂μ) = ∑ x ∈ s, (w x : ℂ) * L (F x) := by
  classical
  by_cases hm : μ = 0
  · subst μ
    exact ⟨∅, fun _ => 0, by simp, by simp⟩
  have : NeZero μ := ⟨hm⟩
  have ha : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr hμ
  have hi : Integrable F μ := by
    have h := (hF.continuousOn.integrableOn_compact (μ := μ) hE).integrable
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  let z : E → V := fun x => F x
  have hr : Set.range z = F '' E := by ext; simp [z]
  have hk : IsCompact (Set.range z) := hr.symm ▸ hE.image hF
  have hmem : ∀ᵐ x ∂μ, F x ∈ convexHull ℝ (Set.range z) :=
    ha.mono fun x hx => subset_convexHull ℝ _ ⟨⟨x,hx⟩,rfl⟩
  have h := (convex_convexHull ℝ _).average_mem (compact_hull hk).isClosed hmem hi
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,h1,he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1] at he
  refine ⟨s, fun i => μ.real univ * w i,
    fun i hi => mul_nonneg measureReal_nonneg (hw i hi), ?_⟩
  intro L
  rw [L.integral_comp_comm hi, ← measure_smul_average, ← he, Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul, map_smul, Complex.real_smul]

end Barycenter


-- Match all pairwise frequency differences at once, including the diagonal.
lemma sample {ι : Type} [Fintype ι] (a : ι) (u : ι → ℝ) :
    ∃ n : ℕ, ∃ w t : Fin n → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, t j ∈ band) ∧
      ∀ x y : ι, kernel (u x - u y) = ∑ j, (w j : ℂ) * wave (u x - u y) (t j) := by
  let F : ℝ → (ι × ι → ℂ) :=
    fun t z => (amp t : ℂ) * wave (u z.1 - u z.2) t
  have hc : Continuous F := by
    apply continuous_pi
    intro z
    exact (by unfold amp; fun_prop : Continuous (fun t => (amp t : ℂ))).mul
      (wave_cont (u z.1 - u z.2))
  have hband : IsCompact band := isCompact_Icc
  have hfin : IsFiniteMeasure (volume.restrict band) :=
    isFiniteMeasure_restrict.mpr hband.measure_lt_top.ne
  have hs : volume.restrict band bandᶜ = 0 := by
    rw [Measure.restrict_apply' hband.measurableSet, compl_inter_self, measure_empty]
  obtain ⟨s, α, hα, he⟩ := finite_integral hband hs F hc
  let e := (Fintype.equivFin (↥s)).symm
  let t := fun j => (↑(e j).val : ℝ)
  let w := fun j => α (e j).val * amp (t j)
  have ht (j) : t j ∈ band := (e j).val.property
  have hw (j) : 0 ≤ w j := mul_nonneg (hα _ (e j).property) (amp_nonneg (ht j))
  have hpair (x y : ι) : kernel (u x - u y) =
      ∑ j, (w j : ℂ) * wave (u x - u y) (t j) := by
    let L : (ι × ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (x,y)
    let g : ↥band → ℂ := fun v => (α v : ℂ) * ((amp v : ℂ) * wave (u x - u y) v)
    have H : kernel (u x - u y) = ∑ v ∈ s, g v := he L
    rw [H, ← Finset.sum_attach, Finset.attach_eq_univ, ← e.sum_comp (fun v => g v.val)]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g, w, t, Complex.ofReal_mul, mul_assoc]
  refine ⟨Fintype.card (↥s), w, t, hw, ?_, ht, hpair⟩
  have h := hpair a a
  rw [sub_self, kernel_zero] at h
  apply Complex.ofReal_injective
  simpa [wave] using h.symm

end AsymmetricFourier.BandAux
