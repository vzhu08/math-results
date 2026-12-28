import AstraLive.Deficit

noncomputable section
namespace NonnegativeControl
open MeasureTheory

variable {d : ℕ} {β : Option (Fin d) → ℝ}

theorem nonneg_col (hβ : β none = 1) (s : ℝ) : 0 ≤ expose (col β s) := by
  rw [expose_col β hβ]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))

theorem wait_cost (hβ : β none = 1) {r : ℝ} (hr : 0 < r) :
    0 < expose (goal β - flow β r (goal β)) := by
  have hi : IntegrableOn (col β) (Set.Icc 0 r) :=
    (col_cont β).continuousOn.integrableOn_compact isCompact_Icc
  rw [← waiting β hr.le, ← expose.integral_comp_comm hi,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  apply intervalIntegral.integral_pos hr (expose.continuous.comp (col_cont β)).continuousOn
    (fun s _ => nonneg_col hβ s)
  refine ⟨0, ⟨le_rfl,hr.le⟩, ?_⟩
  rw [Function.comp_apply,expose_col β hβ,zero_sub,Real.cos_neg,Real.cos_pi_div_four]
  apply mul_pos (Real.exp_pos _)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem finite_integral (β : Option (Fin d) → ℝ) {S : ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hs : μ (Set.Icc 0 S)ᶜ = 0) : Integrable (col β) μ := by
  have hi : IntegrableOn (col β) (Set.Icc 0 S) μ :=
    (col_cont β).continuousOn.integrableOn_compact isCompact_Icc
  unfold IntegrableOn at hi
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)] at hi

theorem earliest (hβ : β none = 1) {N : ℕ} {S : ℝ} {μ : Measure ℝ}
    (h : reach β (start β (horizon N)) S μ) : horizon N ≤ S := by
  obtain ⟨_,hfin,hss,he⟩ := h
  have hi := finite_integral β hss
  by_contra! hlt
  let r := horizon N - S
  have hr : 0 < r := sub_pos.mpr hlt
  have hv : deficit β (horizon N) = (goal β - flow β r (goal β)) +
      advance β r (∫ s, col β s ∂μ) := by
    have ha : flow β (horizon N) (start β (horizon N)) = advance β r
        (flow β S (start β (horizon N))) := by rw [← flow_add,show r+S = horizon N by unfold r; ring]
    rw [deficit,ha]
    change _ = goal β - advance β r (goal β) + _
    have hsum := congrArg (advance β r) he
    rw [map_add] at hsum
    rw [hsum]
    abel
  have hc : 0 ≤ expose (advance β r (∫ s, col β s ∂μ)) := by
    rw [← (advance β r).integral_comp_comm hi,
      ← expose.integral_comp_comm ((advance β r).integrable_comp hi)]
    apply integral_nonneg
    intro s
    change 0 ≤ expose (advance β r (col β s))
    rw [← col_add]
    exact nonneg_col hβ (r+s)
  have hz := expose_deficit β hβ N
  rw [hv,map_add] at hz
  exact (add_pos_of_pos_of_nonneg (wait_cost hβ hr) hc).ne' hz

theorem forced (hβ : β none = 1) {N : ℕ} {μ : Measure ℝ}
    (h : reach β (start β (horizon N)) (horizon N) μ) :
    ∀ᵐ s ∂μ, ∃ k : Fin (N+1), s = site k := by
  obtain ⟨_,hfin,hss,he⟩ := h
  have hi := finite_integral β hss
  have hz := expose_deficit β hβ N
  rw [deficit, sub_eq_iff_eq_add'.mpr he, ← expose.integral_comp_comm hi] at hz
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all μ (nonneg_col hβ)) (expose.integrable_comp hi)).mp hz
  have hs : ∀ᵐ s ∂μ, s ∈ Set.Icc 0 (horizon N) := ae_iff.mpr hss
  filter_upwards [hs,hh] with s hs hv
  apply site_lift hs
  change expose (col β s) = 0 at hv
  rw [expose_col β hβ] at hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (Real.exp_pos _).ne')).symm

end NonnegativeControl
