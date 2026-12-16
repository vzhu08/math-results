import AstraLive.ParametrixEstimates
import AstraLive.OddResolvent

noncomputable section
namespace YoungRuns

open Filter Set Correction
open scoped Topology

def localKernelH (s : ℝ) := kernelH ((criticalH - s : ℝ) : ℂ)
def localInverseH (s : ℝ) := resolventH ((criticalH - s : ℝ) : ℂ)

theorem H_real_radius {s : ℝ} (hs : s ∈ Ioo 0 criticalH) :
    ‖((criticalH-s : ℝ) : ℂ)‖ = criticalH-s := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)]

theorem H_local_unit {s : ℝ} (hs : s ∈ Ioo 0 criticalH) :
    IsUnit (localKernelH s) :=
  (H_resolvent_sum (t := ((criticalH-s : ℝ) : ℂ))
    ((H_real_radius hs).trans_lt (sub_lt_self _ hs.1))).1

theorem H_resolvent_growth : InvGrowth localInverseH := by
  refine ⟨3 * criticalH, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT criticalH_positive] with s hs
  let t := ((criticalH-s : ℝ) : ℂ)
  have he : ‖t‖ = criticalH-s := H_real_radius hs
  have ht : ‖t‖ < criticalH := he.trans_lt (sub_lt_self _ hs.1)
  have hg := (hasSum_geometric_of_lt_one (mul_nonneg oddGrowth_pos.le (norm_nonneg t))
    (oddGrowth_lt_one ht)).mul_left (3 : ℝ)
  have hb := (H_resolvent_sum ht).2.norm_le_of_bounded hg
    (norm_oddPaths (norm_nonneg t) (norm_weightedStep t))
  have hden : 1 - oddGrowth * ‖t‖ = oddGrowth * s := by
    rw [he, mul_sub, oddGrowth_critical]
    ring
  refine (mul_le_mul_of_nonneg_left hb hs.1.le).trans ?_
  rw [hden]
  have hp := hs.1
  have hpos := oddGrowth_pos
  apply le_of_eq
  field_simp
  nlinarith [oddGrowth_critical]

theorem H_local_inverse :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, localInverseH s (localKernelH s z) = z := by
  filter_upwards [Ioo_mem_nhdsGT criticalH_positive] with s hs
  intro z
  change (Ring.inverse (localKernelH s) * localKernelH s) z = z
  rw [Ring.inverse_mul_cancel _ (H_local_unit hs)]
  rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Reduction with no expansion assumed for the inverse. The normalized
K must have scalar asymptotics and its image under the physical kernel
must have the specified vector asymptotics in unweighted lattice norm. -/
theorem conjecture1b_of_parametrix {D : Correction V} {embed : V →ₗ[ℂ] Lattice}
    {test : V → Lattice →L[ℂ] ℂ} {K : ℝ → V → Lattice}
    (ha : D.Approximation embed test localKernelH K)
    (hs : SymmetricGerm (pairInverse localInverseH embed test)) (L : D.LeadingData)
    (he : embed L.o = mass) (ht : ∀ z, test L.o z = z.val 0) :
    Conjecture1b := by
  apply no_recurrence_of_product (d := 3) (by decide) criticalH_positive H_disk_moments
    (ha.estimates H_resolvent_growth H_local_inverse) hs L
  apply H_critical_series.trans
  refine Eventually.of_forall fun s => ?_
  change originH s = test L.o (localInverseH s (embed L.o))
  rw [he, ht]
  rfl

end YoungRuns
