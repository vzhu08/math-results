import AstraLive.OddPointKernel
import AstraLive.OddReflection

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

def plane (x z : ℂ) : FieldQ := fun i j => x^i * z⁻¹^j

def symbol (t x y z : ℂ) := 1 - (oddSymbol (t*x) + oddSymbol (t*y) + oddSymbol (t*z))

def defectI (t y z : ℂ) : FieldQ :=
  fun i j => z⁻¹^j * (t*z⁻¹)^i * wallFactor t i y

def defectJ (t x z : ℂ) : FieldQ :=
  fun i j => x^i * t^j * wallFactor t j z

structure PlaneConditions (t x y z : ℂ) : Prop where
  product : x*y*z = 1
  east : ‖t*x‖ ≤ 1/2
  middle : oddRunDen (t*y) ≠ 0
  south : oddRunDen (t*z) ≠ 0

variable {t x y z : ℂ}

private theorem plane_east (hx : ‖t*x‖ ≤ 1/2) (z : ℂ) (i j : ℕ) :
    HasSum (fun n => jumpTerm t n * plane x z (i+(n+1)) j)
      (oddSymbol (t*x) * plane x z i j) := by
  apply ((full_wave hx).mul_right (plane x z i j)).congr_fun
  intro n
  simp only [jumpTerm, plane, pow_add x i, mul_pow]
  ring

theorem plane_summable (hx : ‖t*x‖ ≤ 1/2) (z : ℂ) : SummableRow t (plane x z) :=
  fun i j => (plane_east hx z i j).summable

private theorem plane_middle (h : PlaneConditions t x y z) (i j : ℕ) :
    (∑ n ∈ Finset.range i, jumpTerm t n * plane x z (i-(n+1)) (j+(n+1))) =
      oddSymbol (t*y) * plane x z i j - defectI t y z i j := by
  have hx : x ≠ 0 := fun hx => by have := h.product; simp [hx] at this
  have hz : z ≠ 0 := fun hz => by have := h.product; simp [hz] at this
  have he : x*y = z⁻¹ := by
    rw [← one_div, eq_div_iff hz]
    exact h.product
  have hy : y = x⁻¹ * z⁻¹ := by rw [← he, inv_mul_cancel_left₀ hx]
  have hd : defectI t y z i j = wallDefect (t*y) i * plane x z i j := by
    rw [defect_factor, defectI, plane, mul_pow, mul_pow, ← he, mul_pow]
    ring
  rw [hd, ← sub_mul, ← truncated_wave h.middle, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  have hk := Finset.mem_range.mp hn
  simp only [jumpTerm, plane, pow_sub₀ x hx (show n+1 ≤ i from hk),
    pow_add z⁻¹ j, hy, mul_pow, inv_pow]
  ring

private theorem plane_south (h : PlaneConditions t x y z) (i j : ℕ) :
    (∑ n ∈ Finset.range j, jumpTerm t n * plane x z i (j-(n+1))) =
      oddSymbol (t*z) * plane x z i j - defectJ t x z i j := by
  have hz : z ≠ 0 := fun hz => by have := h.product; simp [hz] at this
  have hd : defectJ t x z i j = wallDefect (t*z) j * plane x z i j := by
    rw [defect_factor, defectJ, plane, mul_pow, inv_pow]
    field_simp
  rw [hd, ← sub_mul, ← truncated_wave h.south, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  have hk := Finset.mem_range.mp hn
  simp only [jumpTerm, plane, pow_sub₀ _ (inv_ne_zero hz) (show n+1 ≤ j from hk),
    mul_pow, inv_pow, inv_inv]
  ring

/-- The normal multipliers may be large in the two truncated directions. -/
theorem plane_action (h : PlaneConditions t x y z) (i j : ℕ) :
    fieldAction t (plane x z) i j =
      symbol t x y z * plane x z i j + defectI t y z i j + defectJ t x z i j := by
  rw [fieldAction, (plane_east h.east z i j).tsum_eq, plane_middle h,
    plane_south h, symbol]
  ring

end
end YoungRuns
