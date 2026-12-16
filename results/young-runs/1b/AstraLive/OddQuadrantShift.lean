import AstraLive.OddRunWalk
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Basic

namespace YoungRuns
noncomputable section
open scoped Classical

/- Adapted from YoungRuns1a.QuadrantShift. The two step
conventions agree. Use the directions in the checked H definition. -/
def Quadrant (x : LatticePoint) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2

/-- Work on the full lattice with both ends of every step projected to the
quadrant. The kernel acts as identity on the orthogonal complement. -/
abbrev Lattice := ↥(lp (fun _ : LatticePoint => ℂ) 2)
abbrev Operator := Lattice →L[ℂ] Lattice

def mass : Lattice := lp.single 2 (0 : LatticePoint) 1

@[simp] theorem norm_mass : ‖mass‖ = 1 := by
  rw [mass, lp.norm_single (by norm_num), norm_one]

instance : Nontrivial Lattice :=
  ⟨mass, 0, by intro h; have := norm_mass; rw [h, norm_zero] at this; exact zero_ne_one this⟩

def originEntry : Operator →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : LatticePoint => ℂ) 2 0).comp (ContinuousLinearMap.apply ℂ Lattice mass)

theorem originEntry_apply (A : Operator) : originEntry A = (A mass).val 0 := rfl

theorem norm_originEntry (A : Operator) : ‖originEntry A‖ ≤ ‖A‖ := by
  exact (lp.norm_apply_le_norm (by norm_num) (A mass) 0).trans
    ((A.le_opNorm mass).trans_eq (by rw [norm_mass, mul_one]))

def moved (d : LatticePoint) (u : Lattice) (x : LatticePoint) : ℂ :=
  if Quadrant x ∧ Quadrant (x + d) then u.val (x + d) else 0

theorem two_real_pos : 0 < (2 : ENNReal).toReal := by norm_num

theorem move_bound (d : LatticePoint) (u : Lattice) :
    Memℓp (moved d u) 2 ∧
      (∑' x, ‖moved d u x‖ ^ (2 : ENNReal).toReal) ≤ ‖u‖ ^ (2 : ENNReal).toReal := by
  let e := Equiv.addRight d
  have hsum := (e.hasSum_iff).mpr (lp.hasSum_norm two_real_pos u)
  have hle (x : LatticePoint) : ‖moved d u x‖ ^ (2 : ENNReal).toReal ≤
      ‖u.val (e x)‖ ^ (2 : ENNReal).toReal := by
    apply Real.rpow_le_rpow (norm_nonneg _) _ two_real_pos.le
    unfold moved
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hm := Summable.of_nonneg_of_le (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    hle hsum.summable
  exact ⟨(memℓp_gen_iff two_real_pos).mpr hm,
    (hm.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq⟩

def translateLinear (d : LatticePoint) : Lattice →ₗ[ℂ] Lattice where
  toFun u := ⟨moved d u, (move_bound d u).1⟩
  map_add' u v := by
    apply lp.ext
    funext x
    change moved d (u + v) x = moved d u x + moved d v x
    simp only [moved, lp.coeFn_add, Pi.add_apply]
    split <;> simp
  map_smul' c u := by
    apply lp.ext
    funext x
    simp [moved, lp.coeFn_smul]

theorem translate_bound (d : LatticePoint) (u : Lattice) :
    ‖translateLinear d u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) two_real_pos,
    lp.norm_rpow_eq_tsum two_real_pos]
  exact (move_bound d u).2

def translate (d : LatticePoint) : Operator := (translateLinear d).mkContinuous 1 (translate_bound d)

theorem translate_apply (d : LatticePoint) (u : Lattice) (x : LatticePoint) :
    (translate d u).val x =
      if Quadrant x ∧ Quadrant (x + d) then u.val (x + d) else 0 := rfl

theorem norm_translate (d : LatticePoint) : ‖translate d‖ ≤ 1 :=
  (translateLinear d).mkContinuous_norm_le zero_le_one (translate_bound d)

def weightedStep (t : ℂ) (i : Fin 3) : Operator := t • translate (direction i)

theorem norm_weightedStep (t : ℂ) (i : Fin 3) : ‖weightedStep t i‖ ≤ ‖t‖ := by
  rw [weightedStep, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_translate _)

theorem weightedStep_apply (t : ℂ) (i : Fin 3) (u : Lattice) (x : LatticePoint) :
    (weightedStep t i u).val x =
      if Quadrant x ∧ Quadrant (x + direction i) then t * u.val (x + direction i) else 0 := by
  change t * (translate (direction i) u).val x = _
  rw [translate_apply, mul_ite, mul_zero]

end
end YoungRuns
