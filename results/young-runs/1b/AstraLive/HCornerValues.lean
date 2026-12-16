import AstraLive.HDetection
import AstraLive.HOriginLimit
import AstraLive.HPairExact
import AstraLive.HTailReal

/-! Specialization of the two independent cubic limits to the actual
coefficients of the H parametrix. Only finite tail arithmetic remains
after this step. -/
noncomputable section
namespace YoungRuns1b
open YoungRuns1a Filter Topology
open YoungRuns (HJet)
open YoungRuns.HJet (Limit testWave cell cell_injective)

theorem source_test (x : ℝ) :
    testWave source.val (0,x,0) = YoungRuns.chartWave (0,x,0) 0 0 := by
  rw [testWave,tsum_eq_single (0,0)]
  · rw [show cell (Prod.swap (0,0)) = 0 from rfl]
    simp [source,mass,lp.single_apply]
  · intro p hp
    have hh : cell p.swap ≠ 0 := fun h => hp (congrArg Prod.swap
      (cell_injective (show cell p.swap = cell (0,0) from h)))
    simp [source,mass,lp.single_apply,hh]

namespace Setup
variable (S : Setup)

theorem origin : S.p source = (YoungRuns.cornerOriginH : ℂ) := by
  refine (S.p_limit source).unique (Limit.congr
    (f := fun x => YoungRuns.chartWave (0,x,0) 0 0) YoungRuns.h_origin_limit ?_)
  exact Eventually.of_forall fun x => (source_test x).symm

theorem pairing : S.p S.e = (YoungRuns.cornerPairingH : ℂ) := by
  rw [← HJet.pairing_interpret,← HJet.pair_exact]
  obtain ⟨w,hw⟩ := HJet.right_limit (d := 6/5) (by norm_num)
  have hl := HJet.dot_left (HJet.compare_lifts (by norm_num) S.e_limit hw)
  refine (HJet.pairing_extract.limit
    (HJet.fit_near (d := 5/6) HJet.describes_left (by norm_num))
    (HJet.fit_near (d := 6/5) HJet.describes_right (by norm_num)) (by norm_num) hw ?_).symm
  exact (S.p_limit S.e).congr (hl.mono fun _ h => h.symm)

theorem tail :
    ∃ b, S.e.val = YoungRuns.tailDifference b ∧
      ((‖b‖^2:ℝ) : ℂ) = (HJet.total HJet.tailTerms HJet.tailTerms).val := by
  obtain ⟨b,k⟩ := HJet.tail_limit
  exact ⟨b,HJet.tail_source S.e_limit k,(HJet.tail_sq k).symm⟩

end Setup
end YoungRuns1b
