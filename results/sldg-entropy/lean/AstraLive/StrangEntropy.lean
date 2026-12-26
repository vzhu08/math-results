import AstraLive.StrangCells
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An integrated supporting line for u log u at the neutral state. -/
noncomputable section
open MeasureTheory
namespace StrangDG

def phi (x : ℝ) := x * Real.log x

private theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phi a + (1 + Real.log a) * (b-a) ≤ phi b := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have e := mul_le_mul_of_nonneg_right h hb.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hb.ne'] at e
  unfold phi
  linarith

def localH (u : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..1, phi (u x y)

def H (u : State) := ∑ i : Bool, ∑ j : Bool, ∫ x in (0 : ℝ)..1, localH (u i j) x

def weight (i j : Bool) (x : ℝ) := 1 + Real.log (W i j x 0)
def rate (u : State) := ∑ i : Bool, ∑ j : Bool, ∫ x in (0 : ℝ)..1,
  weight i j x * u i j x (1/2)

theorem Line.continuous {f} (h : Line f) : Continuous f := by
  obtain ⟨a,b,e⟩ := h
  rw [funext e]
  fun_prop

private theorem inner_cont {u} (hu : Cell u) (x) :
    Continuous (fun y => phi (u x y)) :=
  Real.continuous_mul_log.comp (hu.2 x).continuous

private theorem outer_cont {u} (hu : Cell u) : Continuous (localH u) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => phi (u x y))
  apply Real.continuous_mul_log.comp (f := fun z : ℝ × ℝ => u z.1 z.2)
  obtain ⟨a,b,c,d,e⟩ := hu.coeffs
  simp_rw [e]
  fun_prop

theorem weight_cont (i j) : ContinuousOn (weight i j) (Set.uIcc 0 1) := by
  apply continuousOn_const.add
  exact ((start i j).1 0).continuous.continuousOn.log fun x hx =>
    (posW i j x (by simpa [Set.uIcc_of_le zero_le_one] using hx)
      0 (Set.left_mem_Icc.mpr zero_le_one)).ne'

private theorem inner_bound {U} (hu : Family U) {t} (hp : Positive (path U t))
    (i j) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    localH (W i j) x + t * (weight i j x * U t i j x (1/2)) ≤
      localH (path U t i j) x := by
  have hv := (hu.tensor t i j).2 x
  have h₀ := (inner_cont (start i j) x).intervalIntegrable (μ := volume) 0 1
  have h₁ := (inner_cont (hu.path t i j) x).intervalIntegrable (μ := volume) 0 1
  have h₂ : IntervalIntegrable (fun y => t * (weight i j x * U t i j x y)) volume 0 1 :=
    (continuous_const.mul (continuous_const.mul hv.continuous)).intervalIntegrable 0 1
  unfold localH
  rw [← hv.integral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₀ h₂]
  apply intervalIntegral.integral_mono_on zero_le_one (h₀.add h₂) h₁
  intro y hy
  have he := tangent (posW i j x hx y hy) (hp i j x hx y hy)
  change phi (W i j x y) + t * ((1 + Real.log (W i j x y)) * U t i j x y) ≤ _
  simp only [path] at he ⊢
  linarith only [he]

theorem supporting_bound {U} (hu : Family U) {t} (hp : Positive (path U t)) :
    H W + t * rate (U t) ≤ H (path U t) := by
  unfold H rate
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h₀ := (outer_cont (start i j)).intervalIntegrable (μ := volume) 0 1
  have h₁ := (outer_cont (hu.path t i j)).intervalIntegrable (μ := volume) 0 1
  have h₂ : IntervalIntegrable (fun x => t * (weight i j x * U t i j x (1/2))) volume 0 1 :=
    (continuousOn_const.mul ((weight_cont i j).mul
      ((hu.tensor t i j).1 (1/2)).continuous.continuousOn)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h₀ h₂]
  exact intervalIntegral.integral_mono_on zero_le_one (h₀.add h₂) h₁ (inner_bound hu hp i j)

end StrangDG
