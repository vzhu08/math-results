import AstraLive.GrowthBase

noncomputable section
namespace NonnegativeControl
open OscMatrix MeasureTheory Filter Topology
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ} {T : ℝ}

theorem growth_rank (D : Finset ℝ) (he : y = ray A x T + ∑ s ∈ D, ray A B s) :
    let F := {w : (↥D → ℝ) | (∀ s, 0 ≤ w s) ∧
        y = ray A x T + ∑ s : ↥D, w s • ray A B s.val}
    let V := Submodule.span ℝ {w : (↥D → ℝ) | ∃ u ∈ F, ∃ v ∈ F, w = u - v}
    D.card ≤ n + Module.finrank ℝ ↥V := by
  intro F V
  let M : (↥D → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w => ∑ s : ↥D, w s • ray A B s.val
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }
  have hm : y = ray A x T + M 1 := by
    change y = ray A x T + ∑ s : ↥D, (1:ℝ) • ray A B s.val
    simpa only [one_smul, Finset.univ_eq_attach, Finset.sum_attach] using he
  have hk : LinearMap.ker M ≤ V := by
    intro w hw
    have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < ((1:↥D → ℝ) + r • w) i := by
      refine eventually_all.mpr fun i => ?_
      have ht : Continuous (fun r : ℝ => 1 + r * w i) := by fun_prop
      exact (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by simp))
    obtain ⟨r, hr, hpos⟩ := (ev.and eventually_mem_nhdsWithin).exists
    have hr0 : 0 < r := hpos
    have hv : y = ray A x T + M (1 + r • w) := by
      rw [map_add, map_smul, LinearMap.mem_ker.mp hw, smul_zero, add_zero]
      exact hm
    apply (V.smul_mem_iff hr0.ne').mp
    apply Submodule.subset_span
    exact ⟨1 + r • w, ⟨fun i => (hr i).le, hv⟩,
      1, ⟨fun i => zero_le_one, hm⟩, (add_sub_cancel_left _ _).symm⟩
  have hdim := M.finrank_range_add_finrank_ker
  have htop := M.range.finrank_le
  have hker := Submodule.finrank_mono hk
  rw [Module.finrank_pi,Fintype.card_coe] at hdim
  rw [Module.finrank_pi,Fintype.card_fin] at htop
  omega


theorem growth_diracs (D : Finset ℝ) (ht : 0 < T)
    (hd : ∀ s ∈ D, s ∈ Set.Icc 0 T) (he : y = ray A x T + ∑ s ∈ D, ray A B s) :
    ∃ μ, reaches A B x y T μ ∧ ∀ s ∈ D, 0 < μ {s} := by
  refine ⟨∑ s ∈ D, Measure.dirac s, ⟨ht.le, by infer_instance, ?_, ?_⟩, ?_⟩
  · rw [sum_apply]
    exact Finset.sum_eq_zero fun i hi => by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem (by simpa using hd i hi)]
  · intro i
    rw [integral_finsetSum_measure (μ := Measure.dirac) (f := fun s => ray A B s i)
      (fun j _ => integrable_dirac (by simp))]
    simp only [integral_dirac, he, Pi.add_apply, Finset.sum_apply, ray]
  · intro s hs
    rw [sum_apply]
    exact lt_of_lt_of_le (show 0 < Measure.dirac s {s} by simp)
      (Finset.single_le_sum (f := fun t => Measure.dirac t {s}) (fun i _ => bot_le) hs)

theorem ray_cont (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ) :
    Continuous (ray A B) :=
  continuousOn_univ.mp (flow_analytic A B).continuousOn

theorem growth_integral {μ : Measure ℝ} (h : reaches A B x y T μ) :
    Integrable (ray A B) μ ∧ y = ray A x T + ∫ s, ray A B s ∂μ := by
  obtain ⟨_, hfin, hs, he⟩ := h
  have ha : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 T := ae_iff.mpr hs
  have hi : Integrable (ray A B) μ := by
    have hc : Integrable (ray A B) (μ.restrict (Set.Icc 0 T)) := (ray_cont A B).integrableOn_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at hc
  refine ⟨hi, ?_⟩
  ext i
  rw [Pi.add_apply, he i]
  exact congrArg ((eflow A T).mulVec x i + ·)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integral_comp_comm hi)

theorem growth_covers (p : (Fin n → ℝ) →L[ℝ] ℝ) (hp : admissible A B T p)
    (D : Finset ℝ) (hd : ∀ t, t ∈ D ↔ t ∈ Set.Icc 0 T ∧ p (ray A B t) = 0)
    (he : y = ray A x T + ∑ s ∈ D, ray A B s)
    (μ : Measure ℝ) (hm : reaches A B x y T μ) : μ (↑D : Set ℝ)ᶜ = 0 := by
  obtain ⟨hi,hv⟩ := growth_integral hm
  have h1 : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 T := ae_iff.mpr hm.2.2.1
  have h2 : (∫ s, p (ray A B s) ∂μ) = 0 := by
    rw [p.integral_comp_comm hi, add_left_cancel (hv.symm.trans he), map_sum]
    exact Finset.sum_eq_zero fun s hs => ((hd s).mp hs).2
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (h1.mono hp.2) (p.integrable_comp hi)).mp h2
  refine ae_iff.mp (show ∀ᵐ s ∂μ, s ∈ (↑D : Set ℝ) from ?_)
  filter_upwards [h1,h3] with s hs hz
  exact (hd s).mpr ⟨hs,hz⟩

end NonnegativeControl
