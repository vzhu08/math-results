import AstraLive.YoungRuns1a.TimeDecay

namespace YoungRuns1a
open MeasureTheory Filter
open scoped ContDiff
noncomputable section

variable {F B : Varying}

def waveTerm (F B : Varying) (n : ℕ) (p : Point) (q : Local) :=
  F q * B q^n * mode p q.2

theorem waveTerm_smooth (hf : TimeTest F) (hb : ContDiff ℝ ∞ B) (n : ℕ) (p : Point) :
    ContDiff ℝ ∞ (waveTerm F B n p) :=
  (hf.smooth.mul (hb.pow n)).mul (((mode_smooth p).of_le (by simp : ∞ ≤ (ω:ℕ∞ω))).comp
    contDiff_snd)

theorem modeTerm_smooth (hf : TimeTest F) (hb : ContDiff ℝ ∞ B) (n : ℕ) (p : Point) :
    ContDiff ℝ ∞ (modeTerm F B n p) :=
  time_integral_smooth (waveTerm_smooth hf hb n p)

theorem modeTerm_deriv (hf : TimeTest F) (hb : ContDiff ℝ ∞ B) (n : ℕ) (p : Point) :
    deriv (modeTerm F B n p) = modeTerm (directional (1,0) F) B n p +
      fun s => (n:ℂ) * modeTerm (fun q => F q * directional (1,0) B q) B (n-1) p s := by
  let U := directional (1,0) F
  let V := fun q => F q * directional (1,0) B q
  have hu : TimeTest U := hf.diff _
  have hv : TimeTest V := hf.mul (directional_smooth hb _)
  have hw := waveTerm_smooth hf hb n p
  funext s
  have hi : Integrable (fun θ => waveTerm U B n p (s,θ)) torus := integrable_torus
    ((waveTerm_smooth hu hb n p).continuous.comp ((continuous_const (y := s)).prodMk continuous_id))
  have hj : Integrable (fun θ => waveTerm V B (n-1) p (s,θ)) torus := integrable_torus
    ((waveTerm_smooth hv hb _ p).continuous.comp ((continuous_const (y := s)).prodMk continuous_id))
  change deriv (fun t => ∫ θ, waveTerm F B n p (t,θ) ∂torus) s =
    (∫ θ, waveTerm U B n p (s,θ) ∂torus) + (n:ℂ) * ∫ θ, waveTerm V B (n-1) p (s,θ) ∂torus
  rw [time_integral_deriv hw,← integral_const_mul,← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  dsimp only
  have hd := ((time_directional hf.smooth s θ).mul ((time_directional hb s θ).pow n)).mul_const
    (mode p θ)
  exact (time_directional hw s θ).unique hd |>.trans (by
    simp only [waveTerm,U,V,Pi.pow_apply]
    ring)

theorem time_deriv_decay (hb : ContDiff ℝ ∞ B) (hn : ∀ q, ‖B q‖ ≤ 3/4)
    (j m k : ℕ) (hf : TimeTest F) :
    ∃ C : ℝ, ∀ (n : ℕ) p s, ((n:ℝ)+1)^k *
      (radius p ^ m * ‖iteratedDeriv j (modeTerm F B n p) s‖) ≤ C := by
  induction j generalizing k F with
  | zero => simpa only [iteratedDeriv_zero] using time_modal_decay hb hn m k hf
  | succ j ih =>
    have hu := hf.diff (1,0)
    have hv := hf.mul (directional_smooth hb (1,0))
    obtain ⟨C,hC⟩ := ih k hu
    obtain ⟨D,hD⟩ := ih (k+1) hv
    refine ⟨C+2^k*D,fun n p s => ?_⟩
    have h₁ := (modeTerm_smooth hu hb n p).contDiffAt (x := s) |>.of_le
      (by simp : (j:ℕ∞ω) ≤ ∞)
    have h₂ := (modeTerm_smooth hv hb (n-1) p).contDiffAt (x := s) |>.of_le
      (by simp : (j:ℕ∞ω) ≤ ∞)
    rw [iteratedDeriv_succ',modeTerm_deriv hf hb,
      iteratedDeriv_add h₁ ((contDiffAt_const (c := (n:ℂ))).mul h₂),iteratedDeriv_const_mul _ h₂]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (pow_nonneg (radius_pos _).le _)) (by positivity)).trans ?_
    rw [norm_mul,Complex.norm_natCast,mul_add,mul_add]
    refine add_le_add (hC n p s) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD (n-1) p s) (by positivity))
    rw [mul_left_comm (radius p^m) (n:ℝ),← mul_assoc,← mul_assoc ((2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_right (pow_shift n k)
      (mul_nonneg (pow_nonneg (radius_pos _).le _) (norm_nonneg _))

end
end YoungRuns1a
