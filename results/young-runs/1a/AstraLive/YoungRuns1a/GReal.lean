import AstraLive.YoungRuns1a.GExact
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace YoungRuns1a.Q105

def real (x : Q105) := (x.a : ℝ) + x.b * Real.sqrt 105

@[simp] theorem rat_real (r : ℚ) : (rat r).real = r := by simp [rat,real]

@[simp] theorem zero_real : real 0 = 0 := by rw [show (0:Q105) = rat 0 from rfl,rat_real]; simp

@[simp] theorem one_real : real 1 = 1 := by rw [show (1:Q105) = rat 1 from rfl,rat_real]; simp

@[simp] theorem add_real (x y : Q105) : (x+y).real = x.real + y.real := by
  change real ⟨x.a+y.a,x.b+y.b⟩ = _
  simp only [real,Rat.cast_add]
  ring

@[simp] theorem sub_real (x y : Q105) : (x-y).real = x.real - y.real := by
  change real ⟨x.a-y.a,x.b-y.b⟩ = _
  simp only [real,Rat.cast_sub]
  ring

@[simp] theorem neg_real (x : Q105) : (-x).real = -x.real := by
  change real ⟨-x.a,-x.b⟩ = _
  simp only [real,Rat.cast_neg]
  ring

@[simp] theorem mul_real (x y : Q105) : (x*y).real = x.real * y.real := by
  change real ⟨x.a*y.a+105*x.b*y.b,x.a*y.b+x.b*y.a⟩ = _
  unfold real
  push_cast
  linear_combination -(x.b:ℝ)*y.b * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)

theorem independent {a b : ℚ} (h : (a:ℝ) + b*Real.sqrt 105 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · simp [hb] at h
    exact ⟨h,hb⟩
  exfalso
  apply (by norm_num : Irrational (Real.sqrt 105))
  refine ⟨-a/b, ?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast hb)]
  linarith

theorem injective : Function.Injective real := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨ha,hb⟩ := independent (a := a-c) (b := b-d) (by
    simp only [real] at h
    push_cast
    linarith)
  rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]

@[simp] theorem inv_real (x : Q105) : (x⁻¹).real = x.real⁻¹ := by
  by_cases hx : x.real = 0
  · have he := injective (hx.trans zero_real.symm)
    rw [he, show (0 : Q105)⁻¹ = 0 by decide +kernel, zero_real, inv_zero]
  have hn : (x.a : ℝ) - x.b*Real.sqrt 105 ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := independent (a := x.a) (b := -x.b) (by push_cast; linarith)
    exact hx (by simp [real,ha,neg_eq_zero.mp hb])
  let d := x.a*x.a-105*x.b*x.b
  have he : (d:ℝ) = x.real * ((x.a:ℝ) - x.b*Real.sqrt 105) := by
    unfold d real
    push_cast
    linear_combination (x.b:ℝ)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
  change real ⟨x.a*d⁻¹,-x.b*d⁻¹⟩ = _
  simp only [real,Rat.cast_mul,Rat.cast_inv,Rat.cast_neg,he]
  unfold real at hx
  field_simp
  ring

end YoungRuns1a.Q105
