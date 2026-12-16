import AstraLive.OddErrorRegular
import AstraLive.OddDiagonal
import AstraLive.OddWaveCriterion

/-! Evaluate the reflected columns on the actual sum-zero plane. -/
noncomputable section
namespace YoungRuns
open Filter Topology
open scoped ContDiff

def chartT (p : AngularPoint) := ((criticalH - p.1 : ℝ) : ℂ)
def chartX (p : AngularPoint) := phase p.2.1
def chartY (p : AngularPoint) := phase p.2.2
def chartZ (p : AngularPoint) := phase (-p.2.1-p.2.2)

def chartWave (p : AngularPoint) := wave (chartT p) (chartX p) (chartY p) (chartZ p)
def chartError (p : AngularPoint) := residual (chartT p) (chartX p) (chartY p) (chartZ p)
def chartWeighted (d : ℂ) (p : AngularPoint) :=
  liftResidual d (chartT p) (chartX p) (chartY p) (chartZ p)
def chartSymbol (p : AngularPoint) := symbol (chartT p) (chartX p) (chartY p) (chartZ p)

theorem chartT_center : Center chartT criticalH :=
  ⟨by simp [chartT], (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.sub contDiff_fst)).contDiffAt⟩

theorem phase_analytic : ContDiff ℝ ω phase :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem chartX_center : Center chartX 1 :=
  ⟨by simp [chartX], (phase_analytic.comp (contDiff_fst.comp contDiff_snd)).contDiffAt⟩

theorem chartY_center : Center chartY 1 :=
  ⟨by simp [chartY], (phase_analytic.comp (contDiff_snd.comp contDiff_snd)).contDiffAt⟩

theorem chartZ_center : Center chartZ 1 :=
  ⟨by simp [chartZ], (phase_analytic.comp ((contDiff_fst.neg.sub contDiff_snd).comp
    contDiff_snd)).contDiffAt⟩

theorem chart_product (p : AngularPoint) : chartX p * chartY p * chartZ p = 1 := by
  unfold chartX chartY chartZ phase
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

theorem chart_response : ∀ᶠ p in 𝓝 (0 : AngularPoint),
    Response (chartT p) (chartSymbol p) (chartWave p) (chartError p) := by
  filter_upwards [eventually_waves chartT_center.tendsto chartX_center.tendsto
    chartY_center.tendsto chartZ_center.tendsto,
    chartT_center.tendsto.norm.eventually (gt_mem_nhds criticalH_norm)] with p h hb
  apply h (chart_product p)
  all_goals
    simp only [norm_mul, chartX, chartY, chartZ, phase_norm, mul_one]
    exact hb.le.trans (by norm_num)

theorem chart_symbol_ray (ρ s r w : ℝ) :
    chartSymbol (angles ρ s r w) = angularLambdaH ρ s r w := by
  have he := bearing_sum ρ w
  rw [Fin.sum_univ_three] at he
  simp only [chartSymbol, symbol, chartT, chartX, chartY, chartZ, angles, angularLambdaH,
    Fin.sum_univ_three]
  rw [show -(r * bearing ρ 0 w) - r * bearing ρ 1 w = r * bearing ρ 2 w by
    linear_combination -r * he]

theorem chart_weighted {d : ℂ} (hd : ‖d‖ ≤ 6/5) :
    ∀ᶠ p in 𝓝 (0 : AngularPoint),
    ContDiffAt ℝ ∞ (chartWeighted d) p ∧ LiftQ d (chartWeighted d p) (chartError p) := by
  have hd : ‖d‖ ≤ 4/3 := hd.trans (by norm_num)
  have h := chartT_center.upResidual chartX_center chartY_center chartZ_center hd
  filter_upwards [h.eventually (by simp),
    chartT_center.upRepresents chartX_center chartY_center chartZ_center hd] with p hp he
  exact ⟨hp.of_le le_top, he⟩

end YoungRuns
