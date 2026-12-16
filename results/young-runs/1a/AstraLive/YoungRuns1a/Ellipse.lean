import AstraLive.YoungRuns1a.Torus
import Mathlib.Analysis.SpecialFunctions.PolarCoord

namespace YoungRuns1a
open MeasureTheory Set Real
noncomputable section

def stretch (ρ : ℝ) : Angle →L[ℝ] Angle :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![ρ, 0; -ρ/2, ρ * √3/2]).toContinuousLinearMap

def area (ρ : ℝ) := ρ^2 * √3/2
def jac (ρ : ℝ) := area ρ * π

theorem stretch_apply (ρ : ℝ) (p : Angle) :
    stretch ρ p = (ρ*p.1,ρ * ((-p.1+√3*p.2)/2)) := by
  unfold stretch
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp
  ring

theorem stretch_det (ρ : ℝ) : (stretch ρ).det = area ρ := by
  unfold stretch area
  rw [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  ring

theorem stretch_bijective {ρ : ℝ} (h : 0 < ρ) : Function.Bijective (stretch ρ) := by
  have hs : 0 < √3 := by positivity
  constructor
  · intro p q he
    rw [stretch_apply,stretch_apply,Prod.mk.injEq] at he
    have h₁ := mul_left_cancel₀ h.ne' he.1
    have h₂ := mul_left_cancel₀ h.ne' he.2
    exact Prod.ext h₁ (mul_left_cancel₀ hs.ne' (by linarith))
  · intro p
    refine ⟨(p.1/ρ,(2*p.2+p.1)/(ρ*√3)),?_⟩
    rw [stretch_apply]
    ext <;> dsimp <;> field_simp
    ring

theorem jac_pos {ρ : ℝ} (h : 0 < ρ) : 0 < jac ρ := by unfold jac area; positivity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem stretch_integral {ρ : ℝ} (h : 0 < ρ) (f : Angle → E) :
    (∫ p, f p) = ∫ p, area ρ • f (stretch ρ p) := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun p _ => ((stretch ρ).hasFDerivAt (x := p)).hasFDerivWithinAt)
    (stretch_bijective h).1.injOn f
  rwa [image_univ,(stretch_bijective h).2.range_eq,setIntegral_univ,setIntegral_univ,
    stretch_det,abs_of_pos (show 0 < area ρ by unfold area; positivity)] at he

def circlePoint (ρ r t : ℝ) := stretch ρ (r * cos t, r * sin t)

theorem circle_lower {ρ r : ℝ} (h : 0 < ρ) (hr : 1 ≤ r) (t : ℝ) :
    ρ / 4 ≤ ‖circlePoint ρ r t‖ := by
  rw [circlePoint,stretch_apply,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_contra! he
  rw [max_lt_iff,abs_lt,abs_lt] at he
  have h₁ : |r*cos t| < 1/4 := by
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_right₀ h).mp <;> linarith [he.1.1,he.1.2]
  have h₂ : |√3*(r*sin t)| < 3/4 := by
    rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_right₀ h).mp <;>
      linarith [he.1.1,he.1.2,he.2.1,he.2.2]
  have ha := pow_lt_pow_left₀ h₁ (abs_nonneg _) (by decide : 2 ≠ 0)
  have hb := pow_lt_pow_left₀ h₂ (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,mul_pow] at ha
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num),mul_pow] at hb
  nlinarith only [ha,hb,one_le_pow₀ hr (n := 2),
    congrArg (r^2 * ·) (cos_sq_add_sin_sq t)]

end
end YoungRuns1a
