import AstraLive.YoungRuns1a.Definitions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace YoungRuns1a
open MeasureTheory Set Complex
open scoped ComplexConjugate
noncomputable section

abbrev Angle := ℝ × ℝ

def periodMeasure : Measure ℝ := volume.restrict (Ioc (-(1/2)) (1/2))

instance : IsFiniteMeasure periodMeasure := by unfold periodMeasure; infer_instance

/-- Angles are in turns, so the centered fundamental domain has volume one. -/
def torus : Measure Angle := periodMeasure.prod periodMeasure

instance : IsFiniteMeasure torus := by unfold torus; infer_instance

def phase (k : ℤ) (s : ℝ) : ℂ := Complex.exp ((k : ℂ) * (2*Real.pi*I) * s)
def mode (p : Point) (s : Angle) := phase p.1 s.1 * phase p.2 s.2

theorem phase_integral (k : ℤ) :
    (∫ s, phase k s ∂periodMeasure) = if k = 0 then 1 else 0 := by
  unfold periodMeasure phase
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  split
  · rename_i h
    subst k
    norm_num
  · rename_i h
    have hc : (k : ℂ)*(2*Real.pi*I) ≠ 0 := by
      exact mul_ne_zero (Int.cast_ne_zero.mpr h) (mul_ne_zero
        (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    rw [integral_exp_mul_complex hc]
    have he : (k : ℂ)*(2*Real.pi*I)*((1/2:ℝ):ℂ) =
        (k : ℂ)*(2*Real.pi*I)*((-(1/2):ℝ):ℂ) + k*(2*Real.pi*I) := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

theorem mode_integral (p : Point) : (∫ s, mode p s ∂torus) = if p = 0 then 1 else 0 := by
  unfold mode torus
  rw [integral_prod_mul (phase p.1) (phase p.2), phase_integral, phase_integral]
  rcases p with ⟨a,b⟩
  simp only [Prod.mk_eq_zero, ite_mul, one_mul, zero_mul, ite_and]

theorem phase_norm (k : ℤ) (s : ℝ) : ‖phase k s‖ = 1 := by
  rw [phase, show (k:ℂ)*(2*Real.pi*I)*s = (((k:ℝ)*(2*Real.pi)*s : ℝ):ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

theorem mode_norm (p : Point) (s : Angle) : ‖mode p s‖ = 1 := by
  rw [mode, norm_mul, phase_norm, phase_norm, mul_one]

theorem phase_sub (m n : ℤ) (s : ℝ) :
    phase (m-n) s = phase m s * conj (phase n s) := by
  rw [phase, phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp [map_ofNat]
  ring

theorem mode_sub (p q : Point) (s : Angle) : mode (p-q) s = mode p s * conj (mode q s) := by
  simp only [mode, Prod.fst_sub, Prod.snd_sub, phase_sub, map_mul]
  ring

theorem mode_orthogonal (p q : Point) :
    (∫ s, mode p s * conj (mode q s) ∂torus) = if p = q then 1 else 0 := by
  simp only [← mode_sub, mode_integral, sub_eq_zero]

theorem mode_integrable (p : Point) : Integrable (mode p) torus := by
  have h (n : ℤ) : Integrable (phase n) periodMeasure := by
    have hc : Continuous (phase n) := by unfold phase; fun_prop
    exact hc.integrableOn_Ioc
  exact (h p.1).mul_prod (h p.2)

end
end YoungRuns1a
