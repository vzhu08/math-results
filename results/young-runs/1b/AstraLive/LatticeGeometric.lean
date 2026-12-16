import AstraLive.OddUniformDecay

/-! Geometric columns as two unilateral resolvents. Working in the
ambient lattice also makes their off-quadrant values explicit. -/
noncomputable section
namespace YoungRuns
open scoped ContDiff Classical

def unitDelay (d : LatticePoint) (a : ℂ) : Operator := 1 - a • translate d

def delaySum (d : LatticePoint) (a : ℂ) : Operator := Ring.inverse (unitDelay d a)

theorem delay_unit (d : LatticePoint) {a : ℂ} (ha : ‖a‖ < 1) : IsUnit (unitDelay d a) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (norm_translate _)) ha

theorem delay_smooth (d : LatticePoint) {a : ℂ} (ha : ‖a‖ < 1) :
    ContDiffAt ℝ ω (delaySum d) a := by
  have hi : ContDiffAt ℝ ω Ring.inverse (unitDelay d a) :=
    contDiffAt_ringInverse ℝ (delay_unit d ha).unit
  exact hi.comp a (contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const))

def geometricQ (x y : ℂ) : Lattice :=
  (delaySum (-1,0) x * delaySum (0,-1) y) mass

variable {x y : ℂ}

theorem geometricQ_smooth (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ω (fun p : ℂ × ℂ => geometricQ p.1 p.2) (x,y) := by
  have h := ((delay_smooth (-1,0) hx).comp (x,y) contDiffAt_fst).mul
    ((delay_smooth (0,-1) hy).comp (x,y) contDiffAt_snd)
  exact ((ContinuousLinearMap.apply ℂ Lattice mass).restrictScalars ℝ).contDiff.contDiffAt.comp
    (x,y) h

theorem delay_entry (d : LatticePoint) (hx : ‖x‖ < 1) (u : Lattice) (p : LatticePoint) :
    (delaySum d x u).val p = u.val p + x * (translate d (delaySum d x u)).val p := by
  have h : unitDelay d x (delaySum d x u) = u := by
    change (unitDelay d x * Ring.inverse (unitDelay d x)) u = _
    rw [Ring.mul_inverse_cancel _ (delay_unit _ hx)]
    rfl
  have he := congrArg (fun v : Lattice => v.val p) h
  change (delaySum d x u).val p - x * (translate d (delaySum d x u)).val p = u.val p at he
  exact sub_eq_iff_eq_add.mp he

theorem geometricQ_outside (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {p : LatticePoint}
    (hp : ¬Quadrant p) : (geometricQ x y).val p = 0 := by
  have hn : p ≠ 0 := by rintro rfl; exact hp ⟨le_rfl,le_rfl⟩
  change (delaySum (-1,0) x (delaySum (0,-1) y mass)).val p = _
  rw [delay_entry _ hx, delay_entry _ hy]
  simp [translate_apply, hp, mass, hn]

theorem delay_y (hy : ‖y‖ < 1) (i j : ℕ) :
    (delaySum (0,-1) y mass).val (i,j) = if i = 0 then y^j else 0 := by
  induction j with
  | zero =>
    rw [delay_entry _ hy, translate_apply, ite_eq_right (by simp [Quadrant])]
    cases i with
    | zero => simp [mass, ← Prod.mk_zero_zero]
    | succ i => simp [mass, lp.single_apply, Pi.single_apply]; omega
  | succ j ih =>
    have hn : ((↑i,↑(j+1)) : LatticePoint) ≠ 0 := by simp; omega
    rw [delay_entry _ hy, translate_apply, ite_eq_left (by simp [Quadrant]; omega),
      show ((↑i,↑(j+1)) : LatticePoint) + (0,-1) = ((↑i,↑j) : LatticePoint) by ext <;> simp,
      ih, mass, lp.single_apply_ne _ _ _ hn]
    split <;> simp [pow_succ']

theorem geometricQ_entry (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (i j : ℕ) :
    (geometricQ x y).val (i,j) = x^i * y^j := by
  change (delaySum (-1,0) x (delaySum (0,-1) y mass)).val (i,j) = _
  induction i with
  | zero =>
    rw [delay_entry _ hx, translate_apply, ite_eq_right (by simp [Quadrant]), delay_y hy]
    simp
  | succ i ih =>
    rw [delay_entry _ hx, translate_apply, ite_eq_left (by simp [Quadrant]; omega),
      show ((↑(i+1),↑j) : LatticePoint) + (-1,0) = ((↑i,↑j) : LatticePoint) by ext <;> simp,
      ih, delay_y hy]
    simp [pow_succ', mul_assoc]

end YoungRuns
