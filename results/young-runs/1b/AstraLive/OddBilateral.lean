import AstraLive.OddQuadrantShift
import AstraLive.OddRunWalkProof

/- Bilateral compression adapted from 1a, using H's
straight_jump_inside for the projected powers. -/

namespace YoungRuns
open scoped Classical InnerProductSpace
noncomputable section

def displacement (i : Row) (k : ℕ) := k • direction i

variable (d : LatticePoint)

theorem lattice_two_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- Permuting coordinates acts isometrically on the full lattice. -/
def reindex (e : LatticePoint ≃ LatticePoint) : Lattice →ₗᵢ[ℂ] Lattice where
  toFun u := ⟨fun x => u.val (e x), (memℓp_gen_iff lattice_two_pos).mpr
    ((e.hasSum_iff.mpr (lp.hasSum_norm lattice_two_pos u)).summable)⟩
  map_add' u v := by rfl
  map_smul' c u := by rfl
  norm_map' u := by
    apply le_antisymm <;>
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) lattice_two_pos]
    · rw [lp.norm_rpow_eq_tsum lattice_two_pos]
      exact (e.hasSum_iff.mpr (lp.hasSum_norm lattice_two_pos u)).tsum_eq.le
    · rw [← ge_iff_le, lp.norm_rpow_eq_tsum lattice_two_pos]
      exact (e.hasSum_iff.mpr (lp.hasSum_norm lattice_two_pos u)).tsum_eq.ge

def shift : Operator := (reindex (Equiv.addRight d)).toContinuousLinearMap

theorem shift_apply (u : Lattice) (x : LatticePoint) : (shift d u).val x = u.val (x+d) := rfl

@[simp] theorem shift_norm (u : Lattice) : ‖shift d u‖ = ‖u‖ :=
  (reindex _).norm_map u

theorem norm_shift : ‖shift d‖ ≤ 1 :=
  (shift d).opNorm_le_bound zero_le_one (by simp)

theorem shift_inner (u v : Lattice) : ⟪shift d u, shift d v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (reindex _).inner_map_map u v

def projectQ : Operator := translate 0

theorem projectQ_apply (u : Lattice) (x : LatticePoint) :
    (projectQ u).val x = if Quadrant x then u.val x else 0 := by
  rw [projectQ, translate_apply, add_zero]
  simp only [and_self]

@[simp] theorem projectQ_idem (u : Lattice) : projectQ (projectQ u) = projectQ u := by
  apply lp.ext
  funext x
  rw [projectQ_apply, projectQ_apply]
  split <;> rfl

theorem projectQ_inner (u v : Lattice) : ⟪projectQ u, v⟫_ℂ = ⟪u, projectQ v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  rw [projectQ_apply, projectQ_apply]
  split <;> simp

theorem shift_pow (i : Fin 3) (k : ℕ) :
    (shift (direction i))^k = shift (displacement i k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext x
    change u.val x = (shift _ u).val x
    rw [shift_apply, show displacement i 0 = 0 by ext <;> simp [displacement], add_zero]
  | succ k ih =>
    rw [pow_succ, ih]
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext x
    rw [mul_apply_eq_comp, shift_apply, shift_apply, shift_apply, add_assoc]
    rw [show displacement i k + direction i = displacement i (k+1) by
      simp only [displacement, succ_nsmul]]

theorem translate_pow (i : Fin 3) (k : ℕ) (hk : 0 < k) :
    (translate (direction i))^k = translate (displacement i k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [displacement]
    | succ k =>
      rw [pow_succ, ih (Nat.succ_pos _)]
      apply ContinuousLinearMap.ext
      intro u
      apply lp.ext
      funext x
      have he : x + displacement i (k+1) + direction i = x + displacement i (k+2) := by
        rw [add_assoc]
        congr 1
        simp only [displacement, succ_nsmul]
      simp only [mul_apply_eq_comp, translate_apply, he]
      by_cases h : Quadrant x ∧ Quadrant (x + displacement i (k+2))
      · have hm := (straight_jump_inside i x (k+2) h.1).mp h.2 (k+1) (by omega)
        change Quadrant (x + displacement i (k+1)) at hm
        simp only [hm, h.1, h.2, and_self, ite_true]
        rw [he]
      · split_ifs <;> tauto

theorem compress_shift_pow (i : Fin 3) (k : ℕ) (hk : 0 < k) :
    projectQ * (shift (direction i))^k * projectQ = (translate (direction i))^k := by
  rw [shift_pow, translate_pow i k hk]
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext x
  simp only [mul_apply_eq_comp, projectQ_apply, shift_apply, translate_apply, ite_and]

end
end YoungRuns
