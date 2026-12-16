import AstraLive.OddWaveAngles

/-! One smooth change of variables localizes an entire family of fields.
The change is the identity near zero and preserves all three walls. -/
noncomputable section
namespace YoungRuns
open Filter Topology
open scoped ContDiff

def planeSize (p : AngularPoint) := p.1^2 + p.2.1^2 + p.2.2^2

theorem planeSize_smooth : ContDiff ℝ ∞ planeSize := by unfold planeSize; fun_prop

theorem planeSize_bound (p : AngularPoint) : ‖p‖^2 ≤ planeSize p := by
  rw [Prod.norm_def, Prod.norm_def]
  unfold planeSize
  simp only [Real.norm_eq_abs, max_def]
  split_ifs <;> nlinarith [sq_abs p.1, sq_abs p.2.1, sq_abs p.2.2,
    sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

structure Localization (P : AngularPoint → Prop) where
  c : AngularPoint → ℝ
  smooth : ContDiff ℝ ∞ c
  inner : c =ᶠ[𝓝 0] fun _ => 1
  good : ∀ p, P (c p • p)

theorem localization {P : AngularPoint → Prop} (h : ∀ᶠ p in 𝓝 0, P p) :
    Nonempty (Localization P) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  let f (p : AngularPoint) := (r^2 - planeSize p) / (r^2/2)
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub planeSize_smooth).div_const _
  refine ⟨⟨fun p => Real.smoothTransition (f p), Real.smoothTransition.contDiff.comp hf, ?_, ?_⟩⟩
  · have he : 1 < f 0 := by
      simp only [f, planeSize, Prod.fst_zero, Prod.snd_zero, zero_pow (by decide : 2 ≠ 0),
        add_zero, sub_zero]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    filter_upwards [hf.continuous.continuousAt.eventually (lt_mem_nhds he)] with p hp
    exact Real.smoothTransition.one_of_one_le (le_of_lt hp)
  · intro p
    apply hh
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    by_cases hp : ‖p‖ < r
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one _)) hp
    · have hz : f p ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [planeSize_bound p]) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos hz, zero_mul]
      exact hr

def OnDiagonal (p : AngularPoint) := Coincidence (chartX p) (chartY p) (chartZ p)

namespace Localization
variable {P : AngularPoint → Prop} (A : Localization P)

def shrink (p : AngularPoint) := A.c p • p

theorem near : A.shrink =ᶠ[𝓝 0] id := by
  filter_upwards [A.inner] with p hp
  simp [shrink, hp]

theorem regular : ContDiff ℝ ∞ A.shrink := A.smooth.smul contDiff_id

theorem walls {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : AngularPoint → E}
    (hs : ∀ p, P p → ContDiffAt ℝ ∞ F p)
    (hz : ∀ p, P p → OnDiagonal p → F p = 0) :
    WallZeros (F ∘ A.shrink) := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun p => ?_
    exact (hs (A.shrink p) (A.good p)).comp p A.regular.contDiffAt
  · intro s x
    apply hz _ (A.good _)
    left
    simp [chartX, chartY]
  · intro s x
    apply hz _ (A.good _)
    right; right
    unfold chartZ chartX
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro s x
    apply hz _ (A.good _)
    right; left
    unfold chartY chartZ
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

end Localization

theorem residual_wall_extension {d : ℂ} (hd : ‖d‖ ≤ 6/5) :
    ∃ F, WallZeros F ∧ ∀ᶠ p in 𝓝 0, LiftQ d (F p) (chartError p) := by
  obtain ⟨A⟩ := localization (chart_weighted hd)
  refine ⟨chartWeighted d ∘ A.shrink, A.walls (fun _ h => h.1) (fun _ h hz =>
    h.2.zero (residual_vanish _ hz)), ?_⟩
  filter_upwards [A.near, chart_weighted hd] with p hp h
  rw [Function.comp_apply, hp]
  exact h.2

end YoungRuns
