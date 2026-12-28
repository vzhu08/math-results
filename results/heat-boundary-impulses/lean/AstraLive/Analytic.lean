import AstraLive.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary
open FormalMultilinearSeries
open scoped NNReal ENNReal

theorem poly_analytic {B q : ℕ → ℝ} (hB : Bound B)
    (hq : ∀ n, |q n| ≤ B n) (hn : ∃ n, q n ≠ 0) (i : Bool) :
    AnalyticOnNhd ℝ (poly q i) (Ioi 0) ∧
      ∃ s : ℝ, 0 < s ∧ poly q i s ≠ 0 := by
  -- The spacing of the heat spectrum gives an ordinary sparse power series.
  let z : ℝ → ℝ := fun s => Real.exp (-(Real.pi ^ 2) * s)
  have hz (s : ℝ) : 0 < z s := Real.exp_pos _
  have hπ : -(Real.pi ^ 2) < 0 := neg_neg_of_pos (pow_pos Real.pi_pos _)
  let sqr : ℕ → ℕ := fun n => n ^ 2
  have inj : Function.Injective sqr := Nat.pow_left_injective (by decide : 2 ≠ 0)
  have hφ (s : ℝ) (n : ℕ) : z s ^ sqr n = φ n s := by
    simp only [z, sqr, ← Real.exp_nat_mul, φ, rate, Nat.cast_pow]
    congr 1
    ring
  let a : ℕ → ℝ := fun n => (if i then sign n else 1) * q n
  have ha (n : ℕ) : |a n| = |q n| := by
    cases i <;> simp [a, sign, abs_mul]
  let b : ℕ → ℝ := Function.extend sqr a 0
  have bs (n : ℕ) : b (sqr n) = a n := inj.extend_apply a 0 n
  have bo (k : ℕ) (hk : k ∉ range sqr) : b k = 0 :=
    Function.extend_apply' (f := sqr) a (0 : ℕ → ℝ) k hk
  let p := ofScalars ℝ b
  have hpoly : poly q i = p.sum ∘ z := by
    funext s
    change (∑' n, a n * φ n s) = ofScalarsSum b (z s)
    rw [ofScalars_sum_eq]
    have hs : Function.support (fun k => b k • z s ^ k) ⊆ range sqr := by
      intro k hk
      by_contra he
      apply hk
      simp [bo k he]
    rw [← inj.tsum_eq hs]
    simp only [bs, smul_eq_mul, hφ]
  -- Summability at each earlier time bounds the radius from below.
  have hr (s : ℝ) (hs : 0 < s) : z s ∈ Metric.eball 0 p.radius := by
    let r : ℝ≥0 := ⟨z (s / 2), (hz _).le⟩
    have hs' : 0 < s / 2 := half_pos hs
    have hzr : z s < r :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (half_lt_self hs) hπ)
    rw [Metric.mem_eball, edist_nndist, nndist_zero_right]
    refine lt_of_lt_of_le (b := (r : ℝ≥0∞)) ?_ (p.le_radius_of_summable ?_)
    · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
        Real.norm_of_nonneg (hz _).le]
      exact hzr
    · refine (inj.summable_iff ?_).mp ?_
      · intro k hk
        simp [p, bo k hk]
      · simp only [Function.comp_def, p, ofScalars_norm, Real.norm_eq_abs, bs, ha,
          show (r : ℝ) = z (s / 2) from rfl, hφ]
        refine (hB.2 _ hs').of_nonneg_of_le (fun n => ?_) (fun n => ?_)
        · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        · exact mul_le_mul_of_nonneg_right (hq n) (Real.exp_pos _).le
  rw [hpoly]
  constructor
  · intro s hs
    have haz : AnalyticAt ℝ z s :=
      AnalyticAt.rexp (f := fun t : ℝ => -(Real.pi ^ 2) * t)
        (analyticAt_const.mul analyticAt_id)
    exact (FormalMultilinearSeries.analyticOnNhd _ (hr s hs)).comp haz
  -- If every positive time were a zero, the sparse series would vanish near zero.
  have hp : 0 < p.radius := lt_of_le_of_lt bot_le (Metric.mem_eball.mp (hr 1 one_pos))
  have hexp := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  rcases hexp.analyticAt.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have hb : b = 0 := (ofScalars_series_eq_zero ℝ).mp (hexp.eq_zero_of_eventually hzero)
    obtain ⟨n, hn⟩ := hn
    have han : a n = 0 := by rw [← bs, hb]; rfl
    exact (hn (abs_eq_zero.mp ((ha n).symm.trans (by rw [han, abs_zero])))).elim
  · have ht : Tendsto z atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun s => (hz s).ne'⟩
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hπ)
    exact ((eventually_gt_atTop 0).and (ht.eventually hne)).exists
end HeatBoundary
