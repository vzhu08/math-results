import AstraLive.YoungRuns1a.GWeightedLimit

/-! Recover the first-coordinate tail by an inverse translated difference
inside the exponentially weighted lattice. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open Filter Topology
open scoped Classical

def unitDelay : Operator := 1 - (3/4:ℂ) • translate (1,0)

theorem delay_unit : IsUnit unitDelay := by
  have hn : ‖(3/4:ℂ) • translate (1,0)‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_translate _)).trans_lt (by norm_num)
  exact ⟨Units.oneSub _ hn,rfl⟩

theorem damp_lift {u : Lattice} {f : FieldQ} (h : LiftQ (4/3) u f) :
    LiftQ 1 (damp u) f := by
  constructor
  · intro p ho
    change dampAt p * u.val p = 0
    rw [h.outside p ho,mul_zero]
  · intro i j
    change dampAt (i,j) * u.val (i,j) = _
    rw [h.inside, ← mul_assoc]
    have he : dampAt (i,j) = (3/4:ℂ)^(i+j) := by simp [dampAt,Quadrant]
    rw [he,← mul_pow,show (3/4:ℂ)*(4/3) = 1 by norm_num]

def tailColumn (d : ℂ) (x : ℝ) := synth d tailModes (offset x)

theorem tail_lift {d : ℂ} (hd : ‖d‖ ≤ 4/3) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), LiftQ d (tailColumn d x) (seq tailModes (offset x)) := by
  have hs : ‖d‖ * (1/2) < 1 := by linarith
  exact (offset_limit.eventually (fit_near describes_tail hs)).mono fun _ h => synth_lift h

theorem tail_rule :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), ∀ i j, seq tailModes (offset x) i j -
      seq tailModes (offset x) (i+1) j = seq rightModes (offset x) i j := by
  filter_upwards [offset_limit.eventually
    (fit_near (d := 1) describes_right (by norm_num))] with x hx i j
  exact seq_tail hx i j

theorem tail_delay :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), unitDelay (tailColumn (4/3) x) =
      rightColumn (4/3) x := by
  filter_upwards [tail_lift (d := 4/3) (by norm_num),
    right_lift (d := 4/3) (by norm_num),tail_rule] with x ht hr he
  refine LiftQ.unique ?_ hr
  constructor
  · intro p ho
    change (tailColumn (4/3) x).val p -
      3/4 * (translate (1,0) (tailColumn (4/3) x)).val p = 0
    simp [ht.outside p ho, translate_apply, ho]
  · intro i j
    change (tailColumn (4/3) x).val (i,j) -
      3/4 * (translate (1,0) (tailColumn (4/3) x)).val (i,j) = _
    rw [ht.inside,translate_apply,ite_eq_left (by simp [Quadrant]; omega),
      show ((↑i,↑j) : Point) + (1,0) = (↑(i+1),↑j) by ext <;> simp,
      ht.inside, ← he,show i+1+j = i+j+1 by omega,pow_succ]
    ring

def tailVector (S : Setup) := damp (Ring.inverse unitDelay (liftedError S))

theorem tail_limit (S : Setup) : Limit (tailColumn 1) (tailVector S) := by
  have hw := right_limit S
  refine ((hw.map (Ring.inverse unitDelay)).map damp).congr ?_
  filter_upwards [tail_delay,tail_lift (d := 1) (by norm_num),
    tail_lift (d := 4/3) (by norm_num)] with x hx h k
  rw [← hx, ← mul_apply_eq_comp (Ring.inverse unitDelay), Ring.inverse_mul_cancel _ delay_unit, one_apply_eq_self]
  exact (damp_lift k).unique h

def difference : Operator := projectQ * (1 - shift (step 0))

theorem tail_source {v b : Lattice} (h : Limit (rightColumn 1) v)
    (k : Limit (tailColumn 1) b) : v = tailDifference b := by
  refine h.unique (Limit.congr (k.map difference) ?_)
  filter_upwards [right_lift (d := 1) (by norm_num),tail_lift (d := 1) (by norm_num),
    tail_rule] with x hr ht he
  refine LiftQ.unique ?_ hr
  constructor
  · intro p hp
    change (projectQ _).val p = _
    rw [projectQ_apply,ite_eq_right hp]
  · intro i j
    change (tailDifference (tailColumn 1 x)).val (i,j) = _
    rw [tailDifference_apply _ _ (by simp [Quadrant]),
      show ((↑i,↑j) : Point) + step 0 = (↑(i+1),↑j) by ext <;> simp [step],
      ht.inside,ht.inside,← he,one_pow,one_pow,one_mul,one_mul,one_mul]

end YoungRuns1a.GJet
