import AstraLive.YoungRuns1a.GConjugate
import AstraLive.YoungRuns1a.GTailExact

/-! Pass to the coordinates of the actual tail limit before comparing the
bilinear geometric sum with the Hilbert norm. Compare lean1b HTailReal.
Here individual pole coefficients can be nonreal. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns Filter Topology
open scoped ComplexConjugate

theorem tail_real {b : Lattice} (h : Limit (tailColumn 1) b) : bar b = b := by
  apply lp.ext
  funext p
  change conj (b.val p) = b.val p
  by_cases hp : Quadrant p
  · obtain ⟨⟨i,j⟩,rfl⟩ : ∃ q, liftCell q = p := ⟨_,lift_lower hp⟩
    have he : Limit (fun x => seq tailModes (offset x) i j) (b.val (liftCell (i,j))) := by
      refine (h.entry _).congr ?_
      filter_upwards [tail_lift (d := 1) (by norm_num)] with x hx
      change (tailColumn 1 x).val (i,j) = _
      rw [hx.inside,one_pow,one_mul]
    have hc : (sumJet i j tailTerms).d.val = b.val (liftCell (i,j)) := by
      apply Cubic.Tracks.limit (sum_tracks describes_tail i j) offset_limit offset_ne he
      filter_upwards [offset_ne] with x hx
      rw [smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ hx)]
    rw [← hc,sum_real]
  · have hz : b.val p = 0 := by
      apply (h.entry p).unique
      refine Limit.congr (f := fun _ => 0) (by simp [Limit]) ?_
      filter_upwards [tail_lift (d := 1) (by norm_num)] with x hx
      exact (hx.outside p hp).symm
    simp [hz]

theorem tail_sq {b : Lattice} (h : Limit (tailColumn 1) b) :
    ‖b‖^2 = cornerTailSq := by
  have hf := fit_near (d := 1) describes_tail (by norm_num)
  have he : Limit (fun x => dot (synth 1 tailModes (offset x)) b) (dot b b) :=
    (h.map (dot b)).congr (Eventually.of_forall fun _ => dot_sym _ _)
  apply Complex.ofReal_injective
  rw [← norm_interpret,← norm_exact,norm_extract.limit hf hf (one_mul _) h he,
    dot,tail_real h,innerSL_apply_apply,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end YoungRuns1a.GJet
