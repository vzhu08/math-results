import AstraLive.Sites

noncomputable section
namespace NonnegativeControl
open Real

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
  simp [phase,Complex.exp_neg]

theorem phase_ne (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

theorem phase_mul_nat (x : ℝ) (n : ℕ) : phase (x*n) = phase x ^ n := by
  unfold phase
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,mul_comm (x : ℂ),mul_assoc,
    Complex.exp_nat_mul]

theorem phase_full : phase (2 * Real.pi) = 1 := by
  simp [phase,Complex.exp_two_pi_mul_I]

theorem phase_horizon (N : ℕ) : phase (horizon N) = -1 := by
  rw [horizon, show (2*(N:ℝ)+1)*Real.pi = 2*Real.pi*N + Real.pi by ring,
    phase_add,phase_mul_nat,phase_full,one_pow,one_mul]
  exact Complex.exp_pi_mul_I

theorem phase_site {N : ℕ} (k : Fin (N+1)) :
    phase (site k) = phase (Real.pi / 4) := by
  rw [site,phase_add,phase_mul_nat,phase_full,one_pow,mul_one]

theorem phase_extra {N : ℕ} (k : Fin (N+1)) (K : ℕ) (a : ℝ) :
    phase (((K:ℝ)+a)*site k) =
    phase ((K+a)*Real.pi/4) * phase (2*Real.pi*a)^k.val := by
  rw [show ((K:ℝ)+a)*site k =
    (K+a)*Real.pi/4 + (2*Real.pi*K+2*Real.pi*a)*k.val by unfold site; ring,
    phase_add,phase_mul_nat,phase_add,phase_mul_nat,phase_full,one_pow,one_mul]

theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase, Complex.exp_ofReal_mul_I_re]

theorem phase_im (x : ℝ) : (phase x).im = Real.sin x := by
  simp [phase, Complex.exp_ofReal_mul_I_im]

theorem base_value :
    (1 - (rho:ℂ) * (-1)) / (1-Complex.I) = ((1-rho:ℝ) : ℂ) * phase (Real.pi/4) := by
  have hn : 1 - Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  rw [div_eq_iff hn]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phase_re,phase_im,Real.sin_pi_div_four,
    Real.cos_pi_div_four,rho]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end NonnegativeControl
