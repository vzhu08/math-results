import AstraLive.Sites

namespace NonnegativeControl
open MeasureTheory

variable {N : ℕ}

private lemma scale_pos (k : Fin (N+1)) : 0 < (1-rho) * Real.exp (site k) :=
  mul_pos gap_pos (Real.exp_pos _)

theorem mass_nonneg {w : Fin (N+1) → ℝ} (hw : ∀ k, 0 ≤ w k) (k) : 0 ≤ mass k w :=
  mul_nonneg (scale_pos k).le (hw k)

theorem atoms_finite (w : Fin (N+1) → ℝ) : IsFiniteMeasure (atoms w) := by
  constructor
  unfold atoms
  rw [sum_apply]
  refine ENNReal.sum_lt_top.mpr fun k _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.ofReal_lt_top

theorem atoms_sites (w : Fin (N+1) → ℝ) : atoms w (Set.Icc 0 (horizon N))ᶜ = 0 := by
  unfold atoms
  rw [sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : site k ∈ Set.Icc 0 (horizon N) := Set.Ioo_subset_Icc_self (site_in k)
  have hn : site k ∉ (Set.Icc 0 (horizon N))ᶜ := fun h => h hk
  rw [smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hn, smul_zero]

private lemma mass_at_site {w : Fin (N+1) → ℝ} (hw : ∀ k, 0 ≤ w k) (k : Fin (N+1)) :
    (atoms w {site k}).toReal = mass k w := by
  unfold atoms
  rw [sum_apply, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one,
      ENNReal.toReal_ofReal (mass_nonneg hw k)]
  · intro j _ hj
    have hne : site j ∉ ({site k} : Set ℝ) := site_inj.ne hj
    rw [smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hne, smul_zero]

theorem atoms_inj {u v : Fin (N+1) → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : atoms u = atoms v) : u = v := by
  funext k
  apply mul_left_cancel₀ (scale_pos k).ne'
  change mass k u = mass k v
  rw [← mass_at_site hu k, ← mass_at_site hv k, h]

theorem atoms_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {w : Fin (N+1) → ℝ} (hw : ∀ i, 0 ≤ w i) (f : ℝ → V) :
    (∫ s, f s ∂atoms w) = ∑ i, mass i w • f (site i) := by
  unfold atoms
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg hw i)]
  · exact fun i _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem supported {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : ∀ᵐ s ∂μ, ∃ i : Fin (N+1), s = site i) :
    ∃ w : Fin (N+1) → ℝ, (∀ i, 0 ≤ w i) ∧ μ = atoms w := by
  let w := fun i : Fin (N+1) => (μ {site i}).toReal / ((1-rho) * Real.exp (site i))
  refine ⟨w, fun i => div_nonneg ENNReal.toReal_nonneg (scale_pos i).le, ?_⟩
  have hmass (i : Fin (N+1)) : ENNReal.ofReal (mass i w) = μ {site i} := by
    unfold mass w
    rw [mul_div_cancel₀ _ (scale_pos i).ne', ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have ha : ∀ᵐ s ∂μ, s ∈ ⋃ i : Fin (N+1), ({site i} : Set ℝ) := by
    simpa only [Set.mem_iUnion, Set.mem_singleton_iff] using hs
  have hd : Pairwise (fun i j : Fin (N+1) =>
      Disjoint ({site i} : Set ℝ) {site j}) :=
    fun _ _ hij => Set.disjoint_singleton.mpr (site_inj.ne hij)
  calc
    μ = μ.restrict (⋃ i : Fin (N+1), ({site i} : Set ℝ)) :=
      (Measure.restrict_eq_self_of_ae_mem ha).symm
    _ = atoms w := by
      rw [Measure.restrict_iUnion (s := fun i : Fin (N+1) => ({site i} : Set ℝ))
        hd (fun i => measurableSet_singleton _), Measure.sum_fintype]
      simp only [atoms, Measure.restrict_singleton, hmass]

theorem singular {w : Fin (N+1) → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : (∑ i, w i) = 1) :
    ¬ regular (horizon N) (atoms w) := by
  rintro ⟨g, _, _, he⟩
  have hac : atoms w ≪ volume := by
    rw [he]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hz (i : Fin (N+1)) : w i = 0 := by
    apply mul_left_cancel₀ (scale_pos i).ne'
    rw [mul_zero]
    change mass i w = 0
    rw [← mass_at_site hw i, hac (measure_singleton _), ENNReal.toReal_zero]
  simp [hz] at h1

theorem regular_finite {S : ℝ} {μ : Measure ℝ} (h : regular S μ) :
    IsFiniteMeasure μ ∧ μ (Set.Icc 0 S)ᶜ = 0 := by
  obtain ⟨g, _, ⟨M, hM⟩, rfl⟩ := h
  constructor
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal M)
      (fun s => ENNReal.ofReal_le_ofReal (hM s).2)) ?_
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
  · apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]

end NonnegativeControl
