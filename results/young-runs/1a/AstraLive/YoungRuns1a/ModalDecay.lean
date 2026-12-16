import AstraLive.YoungRuns1a.Parts

namespace YoungRuns1a
open MeasureTheory
open scoped ContDiff
noncomputable section

theorem geometric_moment (k : ℕ) : ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^k * (3/4)^n ≤ C := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (by norm_num : ‖(3/4:ℝ)‖ < 1)
  have hh : Summable (fun n : ℕ => ((n:ℝ)+1)^k * (3/4)^n) := by
    have ht := ((summable_nat_add_iff 1).mpr h).mul_right (4/3)
    apply ht.congr
    intro n
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  exact ⟨_,fun n => hh.le_tsum n (fun _ _ => by positivity)⟩

variable {f b : ScalarField}

theorem envelope_basic (hf : TestFunction f) (hb : ∀ θ, ‖b θ‖ ≤ 3/4) (n : ℕ) (p : Point) :
    ‖modal (envelope f b n) p‖ ≤ (3/4)^n * ∫ θ, ‖f θ‖ ∂torus := by
  rw [modal, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((integrable_torus hf.smooth.continuous.norm).const_mul _) ?_
  apply Filter.Eventually.of_forall
  intro θ
  simp only [envelope, norm_mul, mode_norm, norm_pow, mul_one]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb θ) _) (norm_nonneg _)

theorem pow_shift (n k : ℕ) :
    ((n:ℝ)+1)^k * n ≤ 2^k * (((n-1:ℕ):ℝ)+1)^(k+1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, Nat.cast_succ, pow_succ, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

theorem modal_power (hb : ContDiff ℝ ∞ b) (hn : ∀ θ, ‖b θ‖ ≤ 3/4) (v : Angle)
    (m k : ℕ) (hf : TestFunction f) :
    ∃ C : ℝ, ∀ (n : ℕ) p, ((n:ℝ)+1)^k *
      (‖exponent p v‖^m * ‖modal (envelope f b n) p‖) ≤ C := by
  induction m generalizing k f with
  | zero =>
    obtain ⟨C,hC⟩ := geometric_moment k
    refine ⟨C * ∫ θ, ‖f θ‖ ∂torus,fun n p => ?_⟩
    rw [pow_zero, one_mul]
    refine (mul_le_mul_of_nonneg_left (envelope_basic hf hn n p) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC n) (integral_nonneg (fun _ => norm_nonneg _))
  | succ m ih =>
    obtain ⟨C,hC⟩ := ih k (hf.diff v)
    obtain ⟨D,hD⟩ := ih (k+1) (hf.mul (diff_smooth hb v))
    refine ⟨C+2^k*D,fun n p => ?_⟩
    rw [pow_succ, mul_assoc (‖exponent p v‖^m)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (modal_envelope hf hb n p v)
      (by positivity)) (by positivity)).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add (hC n p) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD (n-1) p) (by positivity))
    rw [mul_left_comm (‖exponent p v‖^m) (n:ℝ), ← mul_assoc, ← mul_assoc ((2:ℝ)^k)]
    apply mul_le_mul_of_nonneg_right (pow_shift n k)
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

end
end YoungRuns1a
