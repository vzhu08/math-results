import AstraLive.YoungRuns1a.OriginSeries
import AstraLive.CriticalSeries

namespace YoungRuns1a
open Filter Set LogObstruction
open scoped Topology
noncomputable section

/-- Pass the original Fin-indexed equation to the finite range formulation.
The order, tail threshold and coefficients on every shift are unchanged. -/
theorem recurrence_range {a : ℕ → ℂ} (h : EventuallyPRecursive a) :
    YoungRuns.EventuallyPRecursive a := by
  obtain ⟨d, N, p, ⟨i, hi⟩, hp⟩ := h
  let q (k : ℕ) := if h : k < d + 1 then p ⟨k,h⟩ else 0
  have he (j : Fin (d+1)) : q j.val = p j := by simp only [q, dite_eq_left j.isLt]
  refine ⟨N, d, q, ⟨i.val, Nat.le_of_lt_succ i.isLt, by rw [he]; exact hi⟩, ?_⟩
  intro n hn
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [he] using hp n hn

theorem disk_moments : YoungRuns.DiskMoments
    (YoungRuns.stretch 3 (fun n => (G n : ℂ))) (1/2) :=
  fun _ hr hs k => tableau_moments hr hs k

def originG (s : ℝ) : ℂ := originEntry (resolvent ((1/2 - s : ℝ) : ℂ))

theorem critical_series :
    YoungRuns.criticalSeries 3 (1/2) (fun n => (G n : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)] originG := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with s hs
  exact (coeff_resolvent (t := ((1/2-s : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs.2)]
    exact sub_lt_self _ hs.1)).tsum_eq

theorem recurrence_local_equation (h : EventuallyPRecursive (fun n => (G n : ℂ))) :
    ∃ P, (∃ i, P i ≠ 0) ∧ YoungRuns.LocalEulerEquation P
      (YoungRuns.criticalSeries 3 (1/2) (fun n => (G n : ℂ))) :=
  YoungRuns.recurrence_to_local_euler (d := 3) (by decide) (by norm_num : (0:ℝ) < 1/2)
    disk_moments (recurrence_range h)

/-- The remaining input is an all-orders expansion of the actual inverse
entry with the normalized coefficient data of the logarithm obstruction. -/
theorem conjecture1a_of_resolvent_expansion {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Expansion ℂ V) {Q : ℕ → Polynomial ℂ} (hQ : YoungRuns.logCoeffs Q = scalar D)
    (h : YoungRuns.HasLogExpansion originG Q) :
    ¬ EventuallyPRecursive (fun n => (G n : ℂ)) := by
  intro hr
  apply YoungRuns.no_recurrence_of_expansion (d := 3) (by decide)
    (by norm_num : (0:ℝ) < 1/2) disk_moments D hQ _ (recurrence_range hr)
  intro N
  apply (h N).congr'
  filter_upwards [critical_series] with s hs
  rw [hs]

end
end YoungRuns1a
