import AstraLive.YoungRuns1a.TimeTest

namespace YoungRuns1a
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

def modeTerm (F B : Varying) (n : ℕ) (p : Point) (s : ℝ) :=
  modal (envelope (atTime F s) (atTime B s) n) p

variable {F B : Varying}

theorem time_envelope_basic (hf : TimeTest F) (hb : ∀ q, ‖B q‖ ≤ 3/4) (k : ℕ) :
    ∃ C : ℝ, ∀ (n : ℕ) p s, ((n:ℝ)+1)^k * ‖modeTerm F B n p s‖ ≤ C := by
  obtain ⟨D,hD⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  obtain ⟨C,hC⟩ := geometric_moment k
  refine ⟨C*D,fun n p s => ?_⟩
  have he : ∀ θ, ‖atTime B s θ‖ ≤ 3/4 := fun _ => hb _
  have hi : (∫ θ, ‖atTime F s θ‖ ∂torus) ≤ D := by
    rw [← torus_scalar D]
    exact integral_mono ((integrable_torus (hf.at s).smooth.continuous).norm)
      (integrable_const _) (fun θ => hD _)
  refine (mul_le_mul_of_nonneg_left (envelope_basic (hf.at s) he n p) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (hC n) hi (integral_nonneg fun _ => norm_nonneg _)
    ((by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^k * (3/4)^n).trans (hC _))

theorem time_modal_power (hb : ContDiff ℝ ∞ B) (hn : ∀ q, ‖B q‖ ≤ 3/4) (v : Angle)
    (m k : ℕ) (hf : TimeTest F) :
    ∃ C : ℝ, ∀ (n : ℕ) p s, ((n:ℝ)+1)^k *
      (‖exponent p v‖^m * ‖modeTerm F B n p s‖) ≤ C := by
  induction m generalizing k F with
  | zero => simpa only [pow_zero,one_mul] using time_envelope_basic hf hn k
  | succ m ih =>
    obtain ⟨C,hC⟩ := ih k (hf.diff (0,v))
    obtain ⟨D,hD⟩ := ih (k+1) (hf.mul (directional_smooth hb (0,v)))
    refine ⟨C+2^k*D,fun n p s => ?_⟩
    rw [pow_succ, mul_assoc (‖exponent p v‖^m)]
    have he := modal_envelope (hf.at s) (atTime_smooth hb s) n p v
    rw [angle_directional hf.smooth,angle_directional hb] at he
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by positivity)) (by positivity)).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add (hC n p s) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD (n-1) p s) (by positivity))
    rw [mul_left_comm (‖exponent p v‖^m) (n:ℝ), ← mul_assoc, ← mul_assoc ((2:ℝ)^k)]
    exact mul_le_mul_of_nonneg_right (pow_shift n k)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))

theorem time_modal_decay (hb : ContDiff ℝ ∞ B) (hn : ∀ q, ‖B q‖ ≤ 3/4)
    (m k : ℕ) (hf : TimeTest F) :
    ∃ C : ℝ, ∀ (n : ℕ) p s, ((n:ℝ)+1)^k *
      (radius p ^ m * ‖modeTerm F B n p s‖) ≤ C := by
  obtain ⟨A,hA⟩ := time_modal_power hb hn dir₁ 0 k hf
  obtain ⟨B',hB⟩ := time_modal_power hb hn dir₁ m k hf
  obtain ⟨D,hD⟩ := time_modal_power hb hn dir₂ m k hf
  simp only [exponent_first,exponent_second,pow_zero,one_mul] at hA hB hD
  refine ⟨3^m * max A (max B' D),fun n p s => ?_⟩
  let r := max 1 (max ‖p.1‖ ‖p.2‖)
  have hr : radius p ≤ 3*r := by
    have hx := le_max_left (1:ℝ) (max ‖p.1‖ ‖p.2‖)
    have hy := le_max_right (1:ℝ) (max ‖p.1‖ ‖p.2‖)
    unfold radius r
    linarith only [hx,hy,le_max_left ‖p.1‖ ‖p.2‖,le_max_right ‖p.1‖ ‖p.2‖]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radius_pos _).le hr m) (norm_nonneg _))
    (by positivity)).trans ?_
  rw [mul_pow, mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold r
  rcases max_choice (1:ℝ) (max ‖p.1‖ ‖p.2‖) with h|h
  · rw [h,one_pow,one_mul]
    exact le_max_of_le_left (hA n p s)
  · rw [h]
    apply le_max_of_le_right
    rcases max_choice ‖p.1‖ ‖p.2‖ with h|h
    · rw [h]; exact le_max_of_le_left (hB n p s)
    · rw [h]; exact le_max_of_le_right (hD n p s)

end
end YoungRuns1a
