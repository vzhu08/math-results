import AstraLive.YoungRuns1a.ShiftKernel
import AstraLive.YoungRuns1a.Walks

namespace YoungRuns1a
open scoped Classical InnerProductSpace
noncomputable section

variable (d : Point)

theorem lattice_two_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- Permuting coordinates acts isometrically on the full lattice. -/
def reindex (e : Point ≃ Point) : Lattice →ₗᵢ[ℂ] Lattice where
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

theorem shift_apply (u : Lattice) (x : Point) : (shift d u).val x = u.val (x+d) := rfl

@[simp] theorem shift_norm (u : Lattice) : ‖shift d u‖ = ‖u‖ :=
  (reindex _).norm_map u

theorem norm_shift : ‖shift d‖ ≤ 1 :=
  (shift d).opNorm_le_bound zero_le_one (by simp)

theorem shift_inner (u v : Lattice) : ⟪shift d u, shift d v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (reindex _).inner_map_map u v

def projectQ : Operator := translate 0

theorem projectQ_apply (u : Lattice) (x : Point) :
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
    (shift (step i))^k = shift (displacement i k) := by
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
    rw [show displacement i k + step i = displacement i (k+1) by
      ext <;> simp [displacement, add_mul]]

theorem translate_pow (i : Fin 3) (k : ℕ) (hk : 0 < k) :
    (translate (step i))^k = translate (displacement i k) := by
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
      have he : x + displacement i (k+1) + step i = x + displacement i (k+2) := by
        rw [add_assoc]
        congr 1
        ext <;> simp [displacement] <;> ring
      simp only [mul_apply_eq_comp, translate_apply, he]
      by_cases h : Quadrant x ∧ Quadrant (x + displacement i (k+2))
      · have hm := straight_run (show k+1 ≤ k+2 by omega) h.1 h.2
        simp only [hm, h.1, h.2, and_self, ite_true]
        rw [he]
      · split_ifs <;> tauto

theorem compress_shift_pow (i : Fin 3) (k : ℕ) (hk : 0 < k) :
    projectQ * (shift (step i))^k * projectQ = (translate (step i))^k := by
  rw [shift_pow, translate_pow i k hk]
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext x
  simp only [mul_apply_eq_comp, projectQ_apply, shift_apply, translate_apply, ite_and]

end
end YoungRuns1a
