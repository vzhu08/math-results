import AstraLive.OddAtCenter

/-! Exact two-pole decomposition of the signed Fibonacci tail. -/
noncomputable section
namespace YoungRuns

def rateP : ℂ := (((-1 + Real.sqrt 5) / 2 : ℝ) : ℂ)
def rateN : ℂ := (((-1 - Real.sqrt 5) / 2 : ℝ) : ℂ)

theorem rateP_eq : rateP^2 = 1 - rateP := by
  unfold rateP
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem rateN_eq : rateN^2 = 1 - rateN := by
  unfold rateN
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem rates_ne : rateP - rateN ≠ 0 := by
  rw [rateP, rateN, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
  have : 0 < Real.sqrt 5 := by positivity
  linarith

theorem rates_small : ‖rateP‖ < 5/3 ∧ ‖rateN‖ < 5/3 := by
  have := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  rw [rateP, rateN, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_lt, abs_lt]
  constructor <;> constructor <;> nlinarith

theorem jumpCoeff_exact (n : ℕ) :
    (jumpCoeff n : ℂ) = (rateP^n - rateN^n) / (rateP - rateN) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [jumpCoeff]
    | 1 => simp [jumpCoeff, div_self rates_ne]
    | k+2 =>
      rw [jumpCoeff_step, Int.cast_sub, ih k (by omega), ih (k+1) (by omega),
        pow_succ rateP k, pow_succ rateN k, pow_add, pow_add, rateP_eq, rateN_eq]
      ring

def polePart (t v r : ℂ) := t * waveD t v * (r + t*v) / (rateP-rateN)

theorem wallFactor_exact (t v : ℂ) (n : ℕ) :
    wallFactor t n v = polePart t v rateP * rateP^n - polePart t v rateN * rateN^n := by
  rw [wallFactor, jumpCoeff_exact, jumpCoeff_exact, pow_succ, pow_succ]
  unfold polePart
  ring

theorem defectJ_poles (t x z : ℂ) (i j : ℕ) :
    defectJ t x z i j =
      polePart t z rateP * (x^i * (t*rateP)^j) -
      polePart t z rateN * (x^i * (t*rateN)^j) := by
  rw [defectJ, wallFactor_exact, mul_pow, mul_pow]
  ring

theorem defectI_poles (t y z : ℂ) (i j : ℕ) :
    defectI t y z i j =
      polePart t y rateP * ((t*z⁻¹*rateP)^i * z⁻¹^j) -
      polePart t y rateN * ((t*z⁻¹*rateN)^i * z⁻¹^j) := by
  rw [defectI, wallFactor_exact, mul_pow (t*z⁻¹), mul_pow (t*z⁻¹)]
  ring

end YoungRuns
