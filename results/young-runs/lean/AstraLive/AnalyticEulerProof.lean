import AstraLive.AnalyticEuler
import AstraLive.OddRunEulerProof
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace YoungRuns

open scoped BigOperators Topology
open Filter

private noncomputable def moments (F : PowerSeries ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (n : ℂ) ^ k * PowerSeries.coeff n F * z ^ n

private theorem summable_moment_terms {F : PowerSeries ℂ} {r : ℝ}
    (hF : WeightedSummable F r) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Summable (fun n : ℕ => (n : ℂ) ^ k * PowerSeries.coeff n F * z ^ n) := by
  apply Summable.of_norm_bounded (hF k)
  intro n
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr

set_option maxHeartbeats 600000 in
private theorem hasDerivAt_moments {F : PowerSeries ℂ} {r : ℝ}
    (hF : WeightedSummable F r) (hr : 0 < r) (k : ℕ) {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (moments F k)
      (∑' n : ℕ, ((n : ℂ) ^ k * PowerSeries.coeff n F) * (n * z ^ (n - 1))) z := by
  let u (n : ℕ) := r⁻¹ * ((n : ℝ) ^ (k + 1) * ‖PowerSeries.coeff n F‖ * r ^ n)
  have hu : Summable u := (hF (k + 1)).mul_left r⁻¹
  have hball : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) r) := (convex_ball _ _).isPreconnected
  have hzero : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hpoint : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold moments
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (x : ℂ) => (n : ℂ) ^ k * PowerSeries.coeff n F * x ^ n)
    (g' := fun (n : ℕ) (x : ℂ) => ((n : ℂ) ^ k * PowerSeries.coeff n F) * (n * x ^ (n - 1)))
    hu hball hpre ?_ ?_ hzero
    (summable_moment_terms hF k (z := 0) (by simpa using hr.le)) hpoint
  · intro n x _
    simpa [mul_comm] using ((hasDerivAt_id x).pow n).const_mul
      ((n : ℂ) ^ k * PowerSeries.coeff n F)
  · intro n x hx
    have hx' : ‖x‖ ≤ r := (show ‖x‖ < r by simpa [Metric.mem_ball, dist_zero_right] using hx).le
    cases n with
    | zero => simp [u]
    | succ n =>
      simp only [norm_mul, norm_pow, Complex.norm_natCast, Nat.add_sub_cancel]
      calc
        _ ≤ ((↑(n + 1) : ℝ) ^ k * ‖PowerSeries.coeff (n + 1) F‖) *
            ((↑(n + 1) : ℝ) * r ^ n) := by gcongr
        _ = u (n + 1) := by
          unfold u
          rw [pow_succ (↑(n + 1) : ℝ) k, pow_succ r n]
          field_simp [hr.ne']

private theorem analyticEuler_moments {F : PowerSeries ℂ} {r : ℝ}
    (hF : WeightedSummable F r) (hr : 0 < r) (k : ℕ) {z : ℂ} (hz : ‖z‖ < r) :
    analyticEuler (moments F k) z = moments F (k + 1) z := by
  unfold analyticEuler
  rw [(hasDerivAt_moments hF hr k hz).deriv, ← tsum_mul_left]
  unfold moments
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ z n, pow_succ (↑(n + 1) : ℂ) k]
    ring

theorem realize_iterated_euler {F : PowerSeries ℂ} {r : ℝ} (hF : WeightedSummable F r)
    (hr : 0 < r) (k : ℕ) {z : ℂ} (hz : ‖z‖ < r) :
    (analyticEuler^[k]) (realizeSeries F) z =
      ∑' n : ℕ, (n : ℂ) ^ k * PowerSeries.coeff n F * z ^ n := by
  change (analyticEuler^[k]) (realizeSeries F) z = moments F k z
  induction k generalizing z with
  | zero => simp [realizeSeries, moments]
  | succ k ih =>
    have he : (analyticEuler^[k]) (realizeSeries F) =ᶠ[𝓝 z] moments F k := by
      filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_norm continuous_const) hz] with x hx
      exact ih hx
    rw [Function.iterate_succ_apply']
    exact congrArg (z * ·) he.deriv_eq |>.trans (analyticEuler_moments hF hr k hz)

private theorem hasSum_eval_euler {F : PowerSeries ℂ} {r : ℝ}
    (hF : WeightedSummable F r) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r)
    (p : Polynomial ℂ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (evalEuler p F) * z ^ n)
      (∑ k ∈ p.support, p.coeff k * (analyticEuler^[k]) (realizeSeries F) z) := by
  let g (k n : ℕ) :=
    p.coeff k * ((n : ℂ) ^ k * PowerSeries.coeff n F * z ^ n)
  have hsum (k : ℕ) : Summable (g k) := (summable_moment_terms hF k hz.le).mul_left _
  have hf (n : ℕ) : PowerSeries.coeff n (evalEuler p F) * z ^ n = ∑ k ∈ p.support, g k n := by
    rw [coeff_evalEuler, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [g, mul_assoc]
  simp_rw [hf]
  have hterm k : HasSum (g k)
      (p.coeff k * (analyticEuler^[k]) (realizeSeries F) z) := by
    rw [realize_iterated_euler hF hr k hz, ← tsum_mul_left]
    exact (hsum k).hasSum
  exact hasSum_sum (fun k (_ : k ∈ p.support) => hterm k)

private theorem hasSum_shifted_series {F : PowerSeries ℂ} {z v : ℂ} {m : ℕ}
    (h : HasSum (fun n : ℕ => PowerSeries.coeff n F * z ^ n) v) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (PowerSeries.X ^ m * F) * z ^ n)
      (z ^ m * v) := by
  apply (hasSum_nat_add_iff' m).mp
  have hz : (∑ n ∈ Finset.range m,
      PowerSeries.coeff n (PowerSeries.X ^ m * F) * z ^ n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by
      exact Nat.not_le_of_gt (Finset.mem_range.mp hn)), zero_mul]
  rw [hz, sub_zero]
  convert h.mul_left (z ^ m) using 1
  funext n
  rw [PowerSeries.coeff_X_pow_mul, pow_add]
  ring

/-- A homogeneous formal Euler equation holds as an analytic Euler equation on
any open disk where the closed-disk coefficient moments are summable. -/
theorem realize_euler_equation {F : PowerSeries ℂ} {r : ℝ}
    (hF : WeightedSummable F r) (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r)
    (s : Finset ℕ) (shifts : ℕ → ℕ) (q : ℕ → Polynomial ℂ)
    (h : (∑ i ∈ s, PowerSeries.X ^ shifts i * evalEuler (q i) F) = 0) :
    (∑ i ∈ s, z ^ shifts i *
      ∑ k ∈ (q i).support, (q i).coeff k * (analyticEuler^[k]) (realizeSeries F) z) = 0 := by
  have hs (i : ℕ) := hasSum_shifted_series (m := shifts i) (hasSum_eval_euler hF hr hz (q i))
  have hz' (n : ℕ) :
      ∑ i ∈ s, PowerSeries.coeff n (PowerSeries.X ^ shifts i * evalEuler (q i) F) * z ^ n = 0 := by
    rw [← Finset.sum_mul, ← map_sum, h, map_zero, zero_mul]
  calc
    _ = ∑' (n : ℕ), ∑ i ∈ s,
        PowerSeries.coeff n (PowerSeries.X ^ shifts i * evalEuler (q i) F) * z ^ n := by
      rw [Summable.tsum_finsetSum (fun i _ => (hs i).summable)]
      exact Finset.sum_congr rfl fun i _ => (hs i).tsum_eq.symm
    _ = 0 := by simp only [hz', tsum_zero]

end YoungRuns
