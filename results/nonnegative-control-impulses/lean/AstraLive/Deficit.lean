import AstraLive.Flow
import AstraLive.Circle

noncomputable section
namespace NonnegativeControl

variable {d : ℕ} (β : Option (Fin d) → ℝ)

def deficit (T : ℝ) : State d := goal β - flow β T (start β T)

@[simp] theorem col_fst (s : ℝ) : (col β s).1 = Real.exp (-s) := by simp [col,flow]

theorem col_snd (s : ℝ) (j) :
    (col β s).2 j = Real.exp (-s) * phase (β j * s) := by
  simp only [col,flow,mul_one,phase,eig,Complex.ofReal_mul]
  rw [show (s:ℂ) * (-1 + β j * Complex.I) = ↑(-s) + ↑(β j) * (s:ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add,Complex.ofReal_exp]

@[simp] theorem deficit_fst (T : ℝ) : (deficit β T).1 = 1 - rho := by
  simp [deficit,goal,flow,start,Real.exp_neg]
  field_simp

theorem deficit_snd (T : ℝ) (j) : (deficit β T).2 j =
    (1 - rho * phase (β j * T)) / (1 - β j * Complex.I) := by
  have hh : Complex.exp (T * eig β j) = Real.exp (-T) * phase (β j * T) := by
    simpa only [col,flow,mul_one] using col_snd β T j
  have hne := eig_ne β j
  have hne' : 1 - (β j:ℂ) * Complex.I ≠ 0 := by
    rw [← neg_ne_zero,neg_sub,sub_eq_add_neg,add_comm]
    exact hne
  simp only [deficit,goal,flow,start,Prod.snd_sub,Pi.sub_apply,
    Prod.smul_snd,Pi.smul_apply,Complex.real_smul,Complex.ofReal_mul,hh]
  rw [Real.exp_neg,Complex.ofReal_inv]
  have het : (Real.exp T : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos T).ne'
  rw [show eig β j = -(1 - (β j:ℂ) * Complex.I) by unfold eig; ring]
  field_simp

theorem deficit_none (hβ : β none = 1) (N : ℕ) :
    (deficit β (horizon N)).2 none = ((1-rho:ℝ) : ℂ) * phase (Real.pi/4) := by
  rw [deficit_snd,hβ,one_mul,phase_horizon,Complex.ofReal_one,one_mul,base_value]

def expose : State d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun v : State d => v.1 - (phase (-(Real.pi/4)) * v.2 none).re
    map_add' := by intro a b; simp [mul_add]; ring
    map_smul' := by intro c v; simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]; ring
  } : State d →ₗ[ℝ] ℝ)

theorem expose_deficit (hβ : β none = 1) (N : ℕ) :
    expose (deficit β (horizon N)) = 0 := by
  change (deficit β _).1 - (phase _ * (deficit β _).2 none).re = 0
  rw [deficit_fst,deficit_none β hβ,phase_neg,mul_left_comm,inv_mul_cancel₀ (phase_ne _),
    mul_one,Complex.ofReal_re,sub_self]

theorem expose_col (hβ : β none = 1) (s : ℝ) :
    expose (col β s) = Real.exp (-s) * (1 - Real.cos (s - Real.pi/4)) := by
  change (col β s).1 - (phase _ * (col β s).2 none).re = _
  rw [col_fst,col_snd,hβ,one_mul,mul_left_comm,← phase_add,
    show -(Real.pi/4) + s = s-Real.pi/4 by ring,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re]
  ring

end NonnegativeControl
