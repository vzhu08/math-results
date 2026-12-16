import AstraLive.YoungRuns1a.GReal

noncomputable section
namespace YoungRuns1a.GExact

def k : ℂ := Real.sqrt 3 * Complex.I
def val (x : GExact) : ℂ := x.a.real + x.b.real * k

theorem k_sq : k^2 = -3 := by
  rw [k,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),Complex.I_sq]
  norm_num

@[simp] theorem val_rat (r : ℚ) : val (rat r) = r := by simp [val,rat]
@[simp] theorem val_zero : val 0 = 0 := by rw [show (0:GExact) = rat 0 from rfl,val_rat]; simp
@[simp] theorem val_one : val 1 = 1 := by rw [show (1:GExact) = rat 1 from rfl,val_rat]; simp

@[simp] theorem val_sqrt105 : val sqrt105 = ↑(Real.sqrt 105) := by
  simp [val,sqrt105]
  simp [Q105.real]

@[simp] theorem val_sqrtNeg3 : val sqrtNeg3 = k := by simp [val,sqrtNeg3]

@[simp] theorem val_add (x y : GExact) : val (x+y) = val x + val y := by
  change val ⟨x.a+y.a,x.b+y.b⟩ = _
  simp [val]
  ring

@[simp] theorem val_sub (x y : GExact) : val (x-y) = val x - val y := by
  change val ⟨x.a-y.a,x.b-y.b⟩ = _
  simp [val]
  ring

@[simp] theorem val_neg (x : GExact) : val (-x) = -val x := by
  change val ⟨-x.a,-x.b⟩ = _
  simp [val,add_comm]

@[simp] theorem val_mul (x y : GExact) : val (x*y) = val x * val y := by
  change val ⟨x.a*y.a+Q105.rat (-3)*(x.b*y.b),x.a*y.b+x.b*y.a⟩ = _
  norm_num [val]
  linear_combination -(x.b.real:ℂ)*y.b.real * k_sq

@[simp] theorem val_inv (x : GExact) : val x⁻¹ = (val x)⁻¹ := by
  let d := x.a*x.a-Q105.rat (-3)*(x.b*x.b)
  have hd : d.real = x.a.real^2 + 3*x.b.real^2 := by norm_num [d]; ring
  by_cases hz : d.real = 0
  · have ha : x.a = 0 := Q105.injective (by rw [Q105.zero_real]; nlinarith [sq_nonneg x.b.real])
    have hb : x.b = 0 := Q105.injective (by rw [Q105.zero_real]; nlinarith [sq_nonneg x.a.real])
    have hh : x = 0 := by rw [← show GExact.mk x.a x.b = x by rfl,ha,hb]; rfl
    rw [hh,show (0:GExact)⁻¹ = 0 by decide +kernel,val_zero,inv_zero]
  apply eq_inv_of_mul_eq_one_left
  have he : (d.real:ℂ) = ((x.a.real:ℂ) + x.b.real*k) * (x.a.real - x.b.real*k) := by
    rw [hd]
    push_cast
    linear_combination (x.b.real:ℂ)^2 * k_sq
  change val ⟨x.a*d⁻¹,-x.b*d⁻¹⟩ * val x = 1
  simp only [val,Q105.mul_real,Q105.inv_real,Q105.neg_real,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_neg]
  have hn := Complex.ofReal_ne_zero.mpr hz
  field_simp
  linear_combination -he

end YoungRuns1a.GExact
