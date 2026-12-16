import AstraLive.YoungRuns1a.ModalDecay

namespace YoungRuns1a
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

variable {f b : ScalarField}

theorem modal_decay (hf : TestFunction f) (hb : ContDiff ℝ ∞ b) (hn : ∀ θ, ‖b θ‖ ≤ 3/4)
    (m : ℕ) : ∃ C : ℝ, ∀ n p, radius p ^ m * ‖modal (envelope f b n) p‖ ≤ C := by
  obtain ⟨A,hA⟩ := modal_power hb hn dir₁ 0 0 hf
  obtain ⟨B,hB⟩ := modal_power hb hn dir₁ m 0 hf
  obtain ⟨D,hD⟩ := modal_power hb hn dir₂ m 0 hf
  simp only [exponent_first,exponent_second,pow_zero,one_mul] at hA hB hD
  refine ⟨3^m * max A (max B D),fun n p => ?_⟩
  let r := max 1 (max ‖p.1‖ ‖p.2‖)
  have hr : radius p ≤ 3*r := by
    have hx := le_max_left (1:ℝ) (max ‖p.1‖ ‖p.2‖)
    have hy := le_max_right (1:ℝ) (max ‖p.1‖ ‖p.2‖)
    unfold radius r
    linarith only [hx,hy,le_max_left ‖p.1‖ ‖p.2‖,le_max_right ‖p.1‖ ‖p.2‖]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (radius_pos _).le hr m)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold r
  rcases max_choice (1:ℝ) (max ‖p.1‖ ‖p.2‖) with h|h
  · rw [h,one_pow,one_mul]
    exact le_max_of_le_left (hA n p)
  · rw [h]
    apply le_max_of_le_right
    rcases max_choice ‖p.1‖ ‖p.2‖ with h|h
    · rw [h]; exact le_max_of_le_left (hB n p)
    · rw [h]; exact le_max_of_le_right (hD n p)

variable {a s : ℝ}

theorem profile_envelope (ha : Admissible a s) (hb : Admissible (2*a) s)
    (hc : 2*a ≤ 1/3) (i : Band) :
    ∃ f b, TestFunction f ∧ ContDiff ℝ ∞ b ∧ (∀ θ, ‖b θ‖ ≤ 3/4) ∧
      ∀ n, cutProfile a s i n = envelope f b n := by
  let f (θ : Angle) := (cutoff a θ : ℂ) * waveAmp (radialT s) i θ
  let b (θ : Angle) := (cutoff (2*a) θ : ℂ) * waveRatio (radialT s) i θ
  refine ⟨f,b,⟨smooth_cut ha.1 ?_,?_⟩,smooth_cut hb.1 ?_,?_,?_⟩
  · intro θ hθ
    have hi : ContDiffAt ℝ ω (fun u : Angle => (s,u)) θ := by fun_prop
    exact ((ha.2 θ hθ i).1.comp θ hi).of_le (by simp)
  · intro θ hθ
    simp [f, cutoff_outer ha.1 (hc.trans hθ.le)]
  · intro θ hθ
    have hi : ContDiffAt ℝ ω (fun u : Angle => (s,u)) θ := by fun_prop
    exact ((hb.2 θ hθ i).2.1.comp θ hi).of_le (by simp)
  · intro θ
    rcases le_total ‖θ‖ (2*(2*a)) with h|h
    · unfold b
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_abs _ _)).trans (hb.2 θ h i).2.2.2
    · norm_num [b, cutoff_outer hb.1 h]
  · intro n
    funext θ
    rcases lt_or_ge ‖θ‖ (2*a) with h|h
    · simp [envelope, f, b, cutProfile, cutoff_inner hb.1 θ h, mul_assoc]
    · simp [envelope, f, cutProfile, cutoff_outer ha.1 h]

theorem profile_decay (ha : Admissible a s) (hb : Admissible (2*a) s)
    (hc : 2*a ≤ 1/3) (i : Band) (m : ℕ) :
    ∃ C : ℝ, ∀ n p, radius p ^ m * ‖modal (cutProfile a s i n) p‖ ≤ C := by
  obtain ⟨f,b,hf,hb,hn,he⟩ := profile_envelope ha hb hc i
  simp only [he]
  exact modal_decay hf hb hn m

end
end YoungRuns1a
