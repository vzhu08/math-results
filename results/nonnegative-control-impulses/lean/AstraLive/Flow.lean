import AstraLive.SteadyBase

noncomputable section
namespace NonnegativeControl
open MeasureTheory

variable {d : ℕ} (β : Option (Fin d) → ℝ)

theorem eig_ne (j) : eig β j ≠ 0 := by
  intro he
  simpa [eig] using congrArg Complex.re he

def advance (r : ℝ) : State d →L[ℝ] State d :=
  LinearMap.toContinuousLinearMap ({
    toFun := flow β r
    map_add' := by
      intro a b
      ext <;> simp [flow, mul_add]
    map_smul' := by
      intro c v
      apply Prod.ext
      · simp [flow]; ring
      funext j
      simp [flow,Complex.real_smul]
      ring
  } : State d →ₗ[ℝ] State d)

theorem flow_add (s t : ℝ) (v : State d) :
    flow β (s+t) v = advance β s (flow β t v) := by
  change _ = flow β s _
  simp [flow,Real.exp_add,add_mul,Complex.exp_add,mul_assoc]
  ring

@[simp] theorem flow_zero (v : State d) : flow β 0 v = v := by
  simp [flow]

theorem col_add (s t : ℝ) : col β (s+t) = advance β s (col β t) :=
  flow_add β s t _

theorem col_cont : Continuous (col β) := by
  unfold col flow
  fun_prop

theorem waiting {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in Set.Icc 0 r, col β s) = goal β - flow β r (goal β) := by
  have der (x : ℝ) : HasDerivAt (fun s => - flow β s (goal β)) (col β x) x := by
    have hf : HasDerivAt (fun s : ℝ => -(Real.exp (-s) * (1:ℝ))) (Real.exp (-x) * 1) x := by
      convert ((((hasDerivAt_id' x).neg.exp).mul_const 1).neg) using 1
      simp
    have hg (j : Option (Fin d)) :
        HasDerivAt (fun s : ℝ => -(Complex.exp (s * eig β j) * (-1 / eig β j)))
          (Complex.exp (x * eig β j) * 1) x := by
      have h := (((((hasDerivAt_id' x).ofReal_comp).mul_const (eig β j)).cexp).mul_const
        (-1 / eig β j)).neg
      convert h using 1
      have he := eig_ne β j
      push_cast
      field_simp
    exact hf.prodMk (hasDerivAt_pi.mpr hg)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      ((col_cont β).intervalIntegrable _ _), flow_zero]
  abel

end NonnegativeControl
