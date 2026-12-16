import AstraLive.HExactTwo

noncomputable section
namespace YoungRuns

namespace QTwo

theorem no_square (x : QTwo) : x.real ^ 2 ≠ 5 := by
  intro h
  have he : (x*x).real = (rat 5).real := by
    rw [mul_real, ← sq, h, rat_real]
    norm_num
  have hc : QTwo.mk (x.a*x.a+2*x.b*x.b) (x.a*x.b+x.b*x.a) = ⟨5,0⟩ := injective he
  obtain ⟨ha,hb⟩ := QTwo.mk.inj hc
  have hz : x.a = 0 ∨ x.b = 0 := mul_eq_zero.mp (by linarith)
  rcases hz with hz|hz
  · have hr : ((2*x.b : ℚ) : ℝ)^2 = 10 := by
      exact_mod_cast (show (2*x.b : ℚ)^2 = 10 by rw [hz] at ha; linarith)
    have hi : Irrational (Real.sqrt 10) := by norm_num
    apply hi.ne_rat |2*x.b|
    rw [← hr, Real.sqrt_sq_eq_abs, Rat.cast_abs]
  · have hr : (x.a : ℝ)^2 = 5 := by
      exact_mod_cast (show x.a^2 = 5 by rw [hz] at ha; linarith)
    have hi : Irrational (Real.sqrt 5) := by norm_num
    apply hi.ne_rat |x.a|
    rw [← hr, Real.sqrt_sq_eq_abs, Rat.cast_abs]

theorem independent5 {a b : QTwo} (h : a.real + b.real*Real.sqrt 5 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b.real = 0
  · rw [hb, zero_mul, add_zero] at h
    exact ⟨injective (h.trans zero_real.symm),injective (hb.trans zero_real.symm)⟩
  exfalso
  apply no_square (-a*b⁻¹)
  have he : (-a*b⁻¹).real = Real.sqrt 5 := by
    rw [mul_real,neg_real,inv_real,← div_eq_mul_inv,div_eq_iff hb]
    linarith
  rw [he,Real.sq_sqrt (by norm_num)]

end QTwo

namespace HExact

def real (x : HExact) := x.a.real + x.b.real * Real.sqrt 5
def val (x : HExact) : ℂ := x.real

@[simp] theorem rat_real (r : ℚ) : (rat r).real = r := by simp [rat,real]

@[simp] theorem zero_real : real 0 = 0 := by rw [show (0:HExact) = rat 0 from rfl,rat_real]; simp

@[simp] theorem one_real : real 1 = 1 := by rw [show (1:HExact) = rat 1 from rfl,rat_real]; simp

@[simp] theorem add_real (x y : HExact) : (x+y).real = x.real + y.real := by
  change real ⟨x.a+y.a,x.b+y.b⟩ = _
  simp only [real,QTwo.add_real]
  ring

@[simp] theorem sub_real (x y : HExact) : (x-y).real = x.real - y.real := by
  change real ⟨x.a-y.a,x.b-y.b⟩ = _
  simp only [real,QTwo.sub_real]
  ring

@[simp] theorem neg_real (x : HExact) : (-x).real = -x.real := by
  change real ⟨-x.a,-x.b⟩ = _
  simp only [real,QTwo.neg_real]
  ring

@[simp] theorem mul_real (x y : HExact) : (x*y).real = x.real * y.real := by
  change real ⟨x.a*y.a+QTwo.rat 5*(x.b*y.b),x.a*y.b+x.b*y.a⟩ = _
  norm_num [real]
  linear_combination -x.b.real*y.b.real * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

@[simp] theorem inv_real (x : HExact) : (x⁻¹).real = x.real⁻¹ := by
  by_cases hx : x.real = 0
  · obtain ⟨ha,hb⟩ := QTwo.independent5 hx
    have he : x = 0 := by rw [← show HExact.mk x.a x.b = x by rfl,ha,hb]; rfl
    rw [he, show (0 : HExact)⁻¹ = 0 by decide +kernel, zero_real, inv_zero]
  have hn : x.a.real - x.b.real*Real.sqrt 5 ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := QTwo.independent5 (a := x.a) (b := -x.b) (by rw [QTwo.neg_real]; linarith)
    have hz := congrArg QTwo.real hb
    rw [QTwo.neg_real,QTwo.zero_real,neg_eq_zero] at hz
    exact hx (by simp [real,ha,hz])
  let d := x.a*x.a-QTwo.rat 5*(x.b*x.b)
  have he : d.real = x.real * (x.a.real - x.b.real*Real.sqrt 5) := by
    norm_num [d,real]
    linear_combination x.b.real^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  change real ⟨x.a*d⁻¹,-x.b*d⁻¹⟩ = _
  simp only [real,QTwo.mul_real,QTwo.inv_real,QTwo.neg_real,he]
  unfold real at hx
  field_simp
  ring

@[simp] theorem val_mul (x y : HExact) : val (x*y) = val x * val y := by simp [val]
@[simp] theorem val_add (x y : HExact) : val (x+y) = val x + val y := by simp [val]
@[simp] theorem val_sub (x y : HExact) : val (x-y) = val x - val y := by simp [val]
@[simp] theorem val_neg (x : HExact) : val (-x) = -val x := by simp [val]
@[simp] theorem val_inv (x : HExact) : val x⁻¹ = (val x)⁻¹ := by simp [val]
@[simp] theorem val_rat (r : ℚ) : val (rat r) = r := by simp [val]
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_one : val 1 = 1 := by simp [val]
@[simp] theorem val_r2 : val r2 = ↑(Real.sqrt 2) := by simp [val,r2,real]; simp [QTwo.real]
@[simp] theorem val_r5 : val r5 = ↑(Real.sqrt 5) := by simp [val,r5,real]

end HExact
end YoungRuns
