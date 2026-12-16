import AstraLive.HWeightedLimit

/-! Recover the first-coordinate tail by an inverse translated difference
inside the exponentially weighted lattice. -/
noncomputable section
namespace YoungRuns.HJet
open Filter Topology
open scoped Classical

def dampAt (x : LatticePoint) :=
  if Quadrant x then (5/6:ℂ)^(x.1.toNat+x.2.toNat) else 0

theorem damp_point (u : Lattice) (x : LatticePoint) : ‖dampAt x * u.val x‖ ≤ ‖u.val x‖ := by
  apply (norm_mul_le _ _).trans
  apply mul_le_of_le_one_left (norm_nonneg _)
  unfold dampAt
  split
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  · simp

def dampLinear : Lattice →ₗ[ℂ] Lattice where
  toFun u := ⟨fun x => dampAt x * u.val x, u.property.norm.mono (damp_point u)⟩
  map_add' u v := lp.ext (funext fun x => mul_add (dampAt x) (u.val x) (v.val x))
  map_smul' c u := lp.ext (funext fun x => mul_left_comm (dampAt x) c (u.val x))

def damp : Operator :=
  dampLinear.mkContinuous 1 fun u => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (damp_point u)

theorem damp_lift {u : Lattice} {f : FieldQ} (h : LiftQ (6/5) u f) :
    LiftQ 1 (damp u) f := by
  constructor
  · intro p ho
    change dampAt p * u.val p = 0
    rw [h.outside p ho,mul_zero]
  · intro i j
    change dampAt (i,j) * u.val (i,j) = _
    rw [h.inside, ← mul_assoc]
    have he : dampAt (i,j) = (5/6:ℂ)^(i+j) := by simp [dampAt,Quadrant]
    rw [he,← mul_pow,show (5/6:ℂ)*(6/5) = 1 by norm_num]

def tailColumn (d : ℂ) (x : ℝ) := synth d tailModes (unitOffset x)

theorem tail_lift {d : ℂ} (hd : ‖d‖ ≤ 6/5) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), LiftQ d (tailColumn d x) (seq tailModes (unitOffset x)) := by
  have hs : ‖d‖ * (3/4) < 1 := by linarith
  exact (offset_limit.eventually (fit_near describes_tail hs)).mono fun _ h => synth_lift h

theorem tail_rule :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), ∀ i j, seq tailModes (unitOffset x) i j -
      seq tailModes (unitOffset x) (i+1) j = chartError (0,x,0) i j := by
  filter_upwards [offset_limit.eventually
    (fit_near (d := 1) describes_right (by norm_num))] with x hx i j
  rw [← seq_right]
  exact seq_tail hx i j

theorem tail_delay :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), unitDelay (1,0) (5/6) (tailColumn (6/5) x) =
      rightColumn (6/5) x := by
  filter_upwards [tail_lift (d := 6/5) (by norm_num),
    right_lift (d := 6/5) (by norm_num),tail_rule] with x ht hr he
  refine LiftQ.unique ?_ hr
  constructor
  · intro p ho
    change (tailColumn (6/5) x).val p -
      5/6 * (translate (1,0) (tailColumn (6/5) x)).val p = 0
    simp [ht.outside p ho, translate_apply, ho]
  · intro i j
    change (tailColumn (6/5) x).val (i,j) -
      5/6 * (translate (1,0) (tailColumn (6/5) x)).val (i,j) = _
    rw [ht.inside,translate_apply,ite_eq_left (by simp [Quadrant]; omega),
      show ((↑i,↑j) : LatticePoint) + (1,0) = (↑(i+1),↑j) by ext <;> simp,
      ht.inside, ← he,show i+1+j = i+j+1 by omega,pow_succ]
    ring

theorem tail_limit : ∃ b, Limit (tailColumn 1) b := by
  obtain ⟨w,hw⟩ := right_limit (d := 6/5) (by norm_num)
  refine ⟨_, ((hw.map (delaySum (1,0) (5/6))).map damp).congr ?_⟩
  filter_upwards [tail_delay,tail_lift (d := 1) (by norm_num),
    tail_lift (d := 6/5) (by norm_num)] with x hx h k
  rw [← hx, ← mul_apply_eq_comp (delaySum _ _), delaySum, Ring.inverse_mul_cancel _
    (delay_unit _ (by norm_num)), one_apply_eq_self]
  exact (damp_lift k).unique h

def difference : Operator := projectQ * (1 - shift (direction 0))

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
      show ((↑i,↑j) : LatticePoint) + direction 0 = (↑(i+1),↑j) by ext <;> simp [direction],
      ht.inside,ht.inside,← he,one_pow,one_pow,one_mul,one_mul,one_mul]

end YoungRuns.HJet
