import AstraLive.AnalyticEulerProof
import AstraLive.WeakEulerTransfer
import Mathlib.Analysis.Analytic.OfScalars

noncomputable section
namespace YoungRuns

open Filter Set FormalMultilinearSeries
open scoped Topology ContDiff NNReal

theorem analytic_realize {F : PowerSeries ℂ} {r : ℝ} (h : WeightedSummable F r)
    {z : ℂ} (hz : ‖z‖ < r) : AnalyticAt ℂ (realizeSeries F) z := by
  let c := fun n => PowerSeries.coeff n F
  let p := ofScalars ℂ c
  have hp : realizeSeries F = p.sum := by
    funext x
    exact tsum_congr fun n => (ofScalars_apply_eq c x n).symm
  rw [hp]
  have hr := (norm_nonneg _).trans_lt hz
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hl : (R : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable
    simpa only [p, ofScalars_norm, R, c, pow_zero, one_mul] using! h 0
  apply FormalMultilinearSeries.analyticOnNhd
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  apply lt_of_lt_of_le _ hl
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz

theorem analytic_euler_iterate {F : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ F z) (k : ℕ) :
    AnalyticAt ℂ (analyticEuler^[k] F) z := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_id.mul ih.deriv

theorem trace_euler_iterate {F : ℂ → ℂ} {x : ℝ} (hf : AnalyticAt ℂ F x) (k : ℕ) :
    (realEuler^[k] (fun t : ℝ => F t)) x = (analyticEuler^[k] F) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have he : realEuler^[k] (fun t : ℝ => F t) =ᶠ[𝓝 x]
        (fun t : ℝ => (analyticEuler^[k] F) t) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
        hf.eventually_analyticAt] with t ht
      exact ih ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', realEuler, analyticEuler,
      he.deriv_eq, (analytic_euler_iterate hf k).differentiableAt.hasDerivAt.comp_ofReal.deriv]

/-- The series on the real radius, parametrized by total length. -/
def realSeries (F : PowerSeries ℂ) (t : ℝ) := realizeSeries F t

def DiskMoments (F : PowerSeries ℂ) (c : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < c → WeightedSummable F r

theorem DiskMoments.smooth {F : PowerSeries ℂ} {c : ℝ} (h : DiskMoments F c)
    (t : ℝ) (ht : t ∈ Ioo 0 c) : ContDiffAt ℝ ∞ (realSeries F) t := by
  obtain ⟨r, htr, hrc⟩ := exists_between ht.2
  have ht' : ‖(t : ℂ)‖ < r := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  have ha := analytic_realize (h r (ht.1.trans htr).le hrc) ht'
  exact (ha.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t Complex.ofRealCLM.contDiff.contDiffAt

theorem DiskMoments.euler {F : PowerSeries ℂ} {c : ℝ} (h : DiskMoments F c)
    (s : Finset ℕ) (e : ℕ → ℕ) (q : ℕ → Polynomial ℂ)
    (eq : (∑ i ∈ s, PowerSeries.X ^ e i * evalEuler (q i) F) = 0) :
    ∀ t ∈ Ioo (0 : ℝ) c, ∑ i ∈ s, (t : ℂ) ^ e i * actEuler (q i) (realSeries F) t = 0 := by
  intro t ht
  obtain ⟨r, htr, hrc⟩ := exists_between ht.2
  have ht' : ‖(t : ℂ)‖ < r := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  have hr := ht.1.trans htr
  have ha := analytic_realize (h r hr.le hrc) ht'
  unfold actEuler realSeries
  simp_rw [trace_euler_iterate ha]
  exact realize_euler_equation (h r hr.le hrc) hr ht' _ _ _ eq

end YoungRuns
