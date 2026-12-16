import AstraLive.OddPolarGap
import AstraLive.SmoothAlternant

noncomputable section
namespace YoungRuns

open Set
open scoped ContDiff

def angularWall (ρ w : ℝ) := wallProduct (bearing ρ 0 w) (bearing ρ 1 w)

def angularMass (ρ : ℝ) := ∫ w in (0 : ℝ)..1, (angularWall ρ w)^2

@[fun_prop] theorem angularWall_smooth (ρ : ℝ) : ContDiff ℝ ∞ (angularWall ρ) := by
  unfold angularWall wallProduct bearing
  fun_prop

theorem angularWall_half {ρ : ℝ} (hρ : 0 < ρ) : 0 < angularWall ρ (1/2) := by
  have ha : Real.pi * (1/2) = Real.pi/2 := by ring
  have h₀ : ray 0 (1/2) = 0 := by
    change Real.cos (Real.pi * (1/2)) = 0
    rw [ha, Real.cos_pi_div_two]
  have h₁ : ray 1 (1/2) = Real.sqrt 3 / 2 := by
    change (-Real.cos (Real.pi * (1/2)) + Real.sqrt 3 * Real.sin (Real.pi * (1/2)))/2 = _
    rw [ha, Real.cos_pi_div_two, Real.sin_pi_div_two, neg_zero, zero_add, mul_one]
  simp only [angularWall,wallProduct,bearing,h₀,h₁,mul_zero,zero_div,sub_zero,add_zero]
  positivity

theorem angularMass_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < angularMass ρ := by
  exact intervalIntegral.integral_pos zero_lt_one
    (((angularWall_smooth ρ).continuous.pow 2).continuousOn)
    (fun w _ => sq_nonneg _) ⟨1/2,by norm_num, pow_pos (angularWall_half hρ) 2⟩

def angles (ρ s r w : ℝ) := (s,r * bearing ρ 0 w,r * bearing ρ 1 w)

theorem wallProduct_angles (ρ r w : ℝ) :
    wallProduct (r * bearing ρ 0 w) (r * bearing ρ 1 w) = r^3 * angularWall ρ w := by
  unfold angularWall wallProduct
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : ℝ × ℝ × ℝ → E} {B : ℝ × ℝ × ℝ → ℂ} {j : ℝ → ℝ}

theorem WallZeros.on_ray (ha : WallZeros A) (ρ s r w : ℝ) :
    A (angles ρ s r w) = (r^3 * angularWall ρ w) • quotientWalls A (angles ρ s r w) := by
  unfold angles
  rw [ha.factor, wallProduct_angles]

def waveNumerator (ρ : ℝ) (j : ℝ → ℝ) (A : ℝ × ℝ × ℝ → E)
    (B : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) :=
  let z := angles ρ p.1 p.2.1 p.2.2
  ((angularWall ρ p.2.2)^2) • j (p.2.1^2) • (-quotientWalls B z) • quotientWalls A z

omit [CompleteSpace E] in
theorem waveNumerator_smooth (ρ : ℝ) (hj : ContDiff ℝ ∞ j)
    (ha : WallZeros A) (hb : WallZeros B) :
    ContDiff ℝ ∞ (waveNumerator ρ j A B) := by
  have hA := ha.smooth_quotient
  have hB := hb.smooth_quotient
  unfold waveNumerator angles bearing
  dsimp only
  fun_prop

theorem waveNumerator_lead (ρ : ℝ) (j : ℝ → ℝ) {u : E} {v : ℂ}
    (ha : quotientWalls A (0,0,0) = Complex.I • u)
    (hb : quotientWalls B (0,0,0) = Complex.I * v) :
    (∫ w in (0 : ℝ)..1, waveNumerator ρ j A B (0,0,w)) =
      ((↑(angularMass ρ * j 0) : ℂ) * v) • u := by
  have he : (-(Complex.I * v)) • Complex.I • u = v • u := by
    rw [← mul_smul, show -(Complex.I*v)*Complex.I = v by
      rw [neg_mul, mul_right_comm, Complex.I_mul_I]; ring]
  simp only [waveNumerator, angles, zero_mul, zero_pow (by decide : 2 ≠ 0), ha, hb, he]
  rw [intervalIntegral.integral_smul_const, ← mul_smul, mul_smul ((↑(angularMass ρ * j 0) : ℂ)),
    Complex.coe_smul]
  rfl

end YoungRuns
