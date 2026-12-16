import AstraLive.OddWallSeries
import AstraLive.OddQuadrantGap

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
open scoped Classical
noncomputable section

abbrev FieldQ := ℕ → ℕ → ℂ

def restrictQ (u : Lattice) : FieldQ := fun i j => u.val (i, j)

/-- Pointwise action for fields, including plane waves outside ℓ².
Only the first direction has an infinite row. -/
def fieldAction (t : ℂ) (f : FieldQ) (i j : ℕ) :=
  f i j - ((∑' n, jumpTerm t n * f (i+(n+1)) j) +
    (∑ n ∈ Finset.range i, jumpTerm t n * f (i-(n+1)) (j+(n+1))) +
    (∑ n ∈ Finset.range j, jumpTerm t n * f i (j-(n+1))))

def SummableRow (t : ℂ) (f : FieldQ) : Prop :=
  ∀ i j : ℕ, Summable (fun n => jumpTerm t n * f (i+(n+1)) j)

def testAt (u : Lattice) (x : LatticePoint) : Operator →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : LatticePoint => ℂ) 2 x).comp (ContinuousLinearMap.apply ℂ Lattice u)

theorem testAt_apply (u : Lattice) (x : LatticePoint) (A : Operator) : testAt u x A = (A u).val x := rfl

theorem jump_entry (u : Lattice) (x : LatticePoint) (t : ℂ) (r : Fin 3) (n : ℕ) :
    testAt u x (jumpTerm (weightedStep t r) n) =
      jumpTerm t n * (translate (displacement r (n+1)) u).val x := by
  rw [jumpTerm, ← (Int.cast_commute _ _).eq, ← zsmul_eq_mul, map_zsmul,
    zsmul_eq_mul, testAt_apply, weightedStep, pow_scaled_apply, translate_pow _ _ (by omega)]
  change _ * (t^(n+1) * _) = _
  unfold jumpTerm
  ring

variable {t : ℂ}

theorem run_entry (ht : ‖t‖ ≤ 1/2) (u : Lattice) (x : LatticePoint) (r : Fin 3) :
    HasSum (fun n => jumpTerm t n * (translate (displacement r (n+1)) u).val x)
      ((oddRunWeight (weightedStep t r) u).val x) :=
  ((testAt u x).hasSum (jump_sum ((norm_weightedStep t r).trans ht))).congr_fun
    fun n => (jump_entry u x t r n).symm

theorem east_entry (u : Lattice) (i j k : ℕ) :
    (translate (displacement 0 k) u).val (i,j) = restrictQ u (i+k) j := by
  rw [translate_apply, ite_eq_left (by simp [Quadrant, displacement, direction]; omega),
    show ((i,j) : LatticePoint) + displacement 0 k = (↑(i+k), ↑j) by ext <;> simp [displacement, direction]]
  rfl

theorem middle_entry (u : Lattice) (i j k : ℕ) :
    (translate (displacement 1 k) u).val (i,j) =
      if k ≤ i then restrictQ u (i-k) (j+k) else 0 := by
  rw [translate_apply]
  split
  · rename_i h
    have hk : k ≤ i := by simp [Quadrant, displacement, direction] at h; omega
    rw [ite_eq_left hk, show ((i,j) : LatticePoint) + displacement 1 k = (↑(i-k), ↑(j+k)) by
      ext <;> simp [displacement, direction]; omega]
    rfl
  · rename_i h
    rw [ite_eq_right (by intro hk; apply h; simp [Quadrant, displacement, direction]; omega)]

theorem south_entry (u : Lattice) (i j k : ℕ) :
    (translate (displacement 2 k) u).val (i,j) =
      if k ≤ j then restrictQ u i (j-k) else 0 := by
  rw [translate_apply]
  split
  · rename_i h
    have hk : k ≤ j := by simp [Quadrant, displacement, direction] at h; omega
    rw [ite_eq_left hk, show ((i,j) : LatticePoint) + displacement 2 k = (↑i, ↑(j-k)) by
      ext <;> simp [displacement, direction]; omega]
    rfl
  · rename_i h
    rw [ite_eq_right (by intro hk; apply h; simp [Quadrant, displacement, direction]; omega)]

theorem summable_restrictQ (ht : ‖t‖ ≤ 1/2) (u : Lattice) : SummableRow t (restrictQ u) := by
  intro i j
  exact (run_entry ht u (i,j) 0).summable.congr fun n => by rw [east_entry]

/-- Identification of the row formula with the actual rational operator
through the critical circle. -/
theorem fieldAction_restrictQ (ht : ‖t‖ ≤ 1/2) (u : Lattice) :
    restrictQ (kernelH t u) = fieldAction t (restrictQ u) := by
  funext i j
  have h₀ := (run_entry ht u (i,j) 0).tsum_eq
  have h₁ := (run_entry ht u (i,j) 1).tsum_eq
  have h₂ := (run_entry ht u (i,j) 2).tsum_eq
  simp only [east_entry] at h₀
  simp only [middle_entry, mul_ite, mul_zero] at h₁
  simp only [south_entry, mul_ite, mul_zero] at h₂
  rw [tsum_eq_sum (s := Finset.range i) (fun n hn => ite_eq_right (by simp at hn; omega))] at h₁
  rw [tsum_eq_sum (s := Finset.range j) (fun n hn => ite_eq_right (by simp at hn; omega))] at h₂
  rw [fieldAction, restrictQ, kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply,
    lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply, Fin.sum_univ_three,
    ← h₀, ← h₁, ← h₂]
  simp only [Nat.succ_le_iff]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun _ hn => ite_eq_left (Finset.mem_range.mp hn)
  · exact Finset.sum_congr rfl fun _ hn => ite_eq_left (Finset.mem_range.mp hn)

end
end YoungRuns
