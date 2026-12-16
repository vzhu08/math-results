import AstraLive.OddOrigin
import AstraLive.OddBanachWalk
import AstraLive.CriticalSeries
import AstraLive.KauersZeilberger1b

noncomputable section
namespace YoungRuns

open Filter Set LogObstruction
open scoped Topology

/-- The signed operator I minus the three rational step weights.
Outside the quadrant it is the identity. -/
def kernelH (t : ℂ) : Operator := oddWalkKernel (weightedStep t)
def resolventH (t : ℂ) : Operator := Ring.inverse (kernelH t)

theorem H_resolvent_sum {t : ℂ} (ht : ‖t‖ < criticalH) :
    IsUnit (kernelH t) ∧ HasSum (oddPaths (weightedStep t)) (resolventH t) :=
  odd_analytic_walk_inverse (norm_nonneg _) ht (norm_weightedStep t)

theorem H_coeff_resolvent {t : ℂ} (ht : ‖t‖ < criticalH) :
    HasSum (fun m : ℕ => PowerSeries.coeff m seriesH * t^m) (originEntry (resolventH t)) :=
  (originEntry.hasSum (H_resolvent_sum ht).2).congr_fun fun m => (oddPaths_origin m t).symm

/-- The actual rectangular tableau count has this generating series on
the whole open disk up to the critical point. -/
theorem H_tableau_resolvent {t : ℂ} (ht : ‖t‖ < criticalH) :
    HasSum (fun n : ℕ => (H n : ℂ) * t^(3*n)) (originEntry (resolventH t)) := by
  have hi : Function.Injective (fun n : ℕ => 3*n) := by intro i j h; dsimp at h; omega
  have hz (m : ℕ) (h : m ∉ Set.range (fun n : ℕ => 3*n)) :
      originEntry (oddPaths (weightedStep t) m) = 0 := by
    have hd : ¬ 3 ∣ m := by rintro ⟨n, rfl⟩; exact h ⟨n, rfl⟩
    simp [oddPaths_origin, seriesH, stretch, hd]
  exact ((hi.hasSum_iff (f := fun m => originEntry (oddPaths (weightedStep t) m)) hz).mpr
    (originEntry.hasSum (H_resolvent_sum ht).2)).congr_fun (fun n => (oddPaths_origin_three n t).symm)

theorem H_coeff_bound (m : ℕ) :
    ‖PowerSeries.coeff m seriesH‖ ≤ 3 * oddGrowth^m := by
  have hb := (norm_originEntry _).trans
    (norm_oddPaths (norm_nonneg _) (norm_weightedStep (1 : ℂ)) m)
  simpa [oddPaths_origin] using hb

theorem H_disk_moments : DiskMoments seriesH criticalH := by
  intro r hr hs k
  have h : ‖oddGrowth * r‖ < 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg oddGrowth_pos.le hr)]
    exact oddGrowth_lt_one hs
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((summable_pow_mul_geometric_of_norm_lt_one k h).mul_left 3)
  intro m
  calc
    _ ≤ (m : ℝ)^k * (3 * oddGrowth^m) * r^m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (H_coeff_bound m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The real positive germ of the origin entry, in the affine coordinate. -/
def originH (s : ℝ) := originEntry (resolventH ((criticalH - s : ℝ) : ℂ))

theorem H_critical_series :
    criticalSeries 3 criticalH (fun n => (H n : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] originH := by
  filter_upwards [Ioo_mem_nhdsGT criticalH_positive] with s hs
  exact (H_coeff_resolvent (t := ((criticalH-s : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)]
    exact sub_lt_self _ hs.1)).tsum_eq

theorem H_recurrence_to_local_euler (h : EventuallyPRecursive (fun n => (H n : ℂ))) :
    ∃ P, (∃ i, P i ≠ 0) ∧ LocalEulerEquation P
      (criticalSeries 3 criticalH (fun n => (H n : ℂ))) :=
  recurrence_to_local_euler (by decide) criticalH_positive H_disk_moments h

/-- All counting, convergence, differential equation and weak comparison
steps are discharged. The inputs here concern the actual inverse at its
critical point and the normalized expansion of the original obstruction. -/
theorem conjecture1b_of_resolvent_expansion {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Expansion ℂ V) {Q : ℕ → Polynomial ℂ} (hQ : logCoeffs Q = scalar D)
    (h : HasLogExpansion originH Q) : Conjecture1b := by
  apply no_recurrence_of_expansion (d := 3) (by decide) criticalH_positive H_disk_moments D hQ
  intro N
  apply (h N).congr'
  filter_upwards [H_critical_series] with s hs
  rw [hs]

end YoungRuns
