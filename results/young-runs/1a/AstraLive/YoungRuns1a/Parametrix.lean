import AstraLive.YoungRuns1a.Bilinear
import AstraLive.YoungRuns1a.Approach
import AstraLive.YoungRuns1a.Reduction
import AstraLive.YoungRuns1a.Moments
import AstraLive.ParametrixEstimates

namespace YoungRuns1a
open Filter Set YoungRuns YoungRuns.Correction
open scoped Topology
noncomputable section

def nearKernel (s : ℝ) : Operator := L ((1/2 - s : ℝ) : ℂ)
def nearInverse (s : ℝ) : Operator := resolvent ((1/2 - s : ℝ) : ℂ)

theorem inverse_growth : InvGrowth nearInverse := by
  refine ⟨1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with s hs
  rw [← le_div_iff₀' hs.1]
  apply (nearInverse s).opNorm_le_bound (by have := hs.1; positivity)
  intro u
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs.1, mul_comm]
  have ht := (sub_pos.mpr hs.2).le
  have hu := sub_lt_self (1/2) hs.1
  have hm := subcritical_mass ht hu.le
  rw [sub_sub_cancel] at hm
  exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
    (subcritical_inverse_bound ht hu u)

theorem local_left_inverse :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u, nearInverse s (nearKernel s u) = u := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with s hs
  intro u
  have h : IsUnit (nearKernel s) := L_unit (by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hs.2).le]
    exact sub_lt_self _ hs.1)
  change (Ring.inverse (nearKernel s) * nearKernel s) u = u
  rw [Ring.inverse_mul_cancel _ h, one_apply_eq_self]

def source : rapidSpace := ⟨mass, mass_rapid⟩

def probe (u : rapidSpace) := test u.val

def actualPair := pairInverse nearInverse rapidSpace.subtype probe

theorem actual_symmetric : SymmetricGerm actualPair := by
  intro x y
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with s hs
  exact test_resolvent (sub_pos.mpr hs.2).le (sub_lt_self _ hs.1) x.val y.val

theorem source_series :
    YoungRuns.criticalSeries 3 (1/2) (fun n => (G n : ℂ)) =ᶠ[𝓝[>] (0:ℝ)]
      fun s => actualPair s source source := by
  apply critical_series.trans
  exact Eventually.of_forall fun s => (test_mass (nearInverse s mass)).symm

theorem bar_tail (b : Lattice) : bar (tailDifference b) = tailDifference (bar b) := by
  apply lp.ext
  funext x
  rw [bar_apply, tailDifference, tailDifference, projectQ_apply, projectQ_apply]
  split
  · rw [lp.coeFn_sub, lp.coeFn_sub, Pi.sub_apply, Pi.sub_apply, shift_apply, shift_apply,
      bar_apply, bar_apply, map_sub]
  · exact map_zero _

theorem actual_margins (e : rapidSpace) (b : Lattice)
    (he : e.val = tailDifference b) (hb : ‖b‖^2 = cornerTailSq) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ‖actualPair s source e‖ ≤ 7 ∧ ‖actualPair s e e‖ ≤ 4 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)] with s hs
  have ht : 49/100 ≤ (1/2:ℝ) - s := by linarith [hs.2]
  have hu := sub_lt_self (1/2) hs.1
  change ‖test mass (nearInverse s e.val)‖ ≤ 7 ∧ ‖test e.val (nearInverse s e.val)‖ ≤ 4
  rw [he, test_mass, test_apply, bar_tail]
  refine ⟨(corner_margins ht hu b hb).1, (resolvent_pair_bound ht hu (bar b) b).trans ?_⟩
  rw [norm_bar]
  nlinarith only [hb.trans_lt corner_value_enclosures.2.2.2]

end
end YoungRuns1a
