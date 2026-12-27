import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set
noncomputable section
namespace LogMoment
namespace PowerTaylor

private def rem₀ (q z : ℝ) :=
  (1+z)^q - (1 + q*z + (q*(q-1)/2)*z^2)
private def rem₁ (q z : ℝ) :=
  q*(1+z)^(q-1) - (q + q*(q-1)*z)
private def rem₂ (q z : ℝ) :=
  q*(q-1)*(1+z)^(q-2) - q*(q-1)
private def rem₃ (q z : ℝ) :=
  q*(q-1)*(q-2)*(1+z)^(q-3)

private lemma deriv_power (q z : ℝ) (hz : |z| ≤ 1/2) :
    HasDerivAt (fun t : ℝ => (1+t)^q) (q*(1+z)^(q-1)) z := by
  have hp : 0 < 1+z := by linarith only [(abs_le.mp hz).1]
  simpa only [one_mul] using
    ((hasDerivAt_id' z).const_add 1).rpow_const (p := q) (.inl hp.ne')

private lemma deriv₀ (q z : ℝ) (hz : |z| ≤ 1/2) :
    HasDerivAt (rem₀ q) (rem₁ q z) z := by
  have hi := hasDerivAt_id' z
  have hpoly := ((hi.const_mul q).const_add 1).add ((hi.pow 2).const_mul (q*(q-1)/2))
  convert (deriv_power q z hz).sub hpoly using 1
  · rfl
  · unfold rem₁
    norm_num
    ring

private lemma deriv₁ (q z : ℝ) (hz : |z| ≤ 1/2) :
    HasDerivAt (rem₁ q) (rem₂ q z) z := by
  have hpoly := ((hasDerivAt_id' z).const_mul (q*(q-1))).const_add q
  convert ((deriv_power (q-1) z hz).const_mul q).sub hpoly using 1
  · rfl
  · unfold rem₂
    rw [show q-1-1 = q-2 by ring]
    ring

private lemma deriv₂ (q z : ℝ) (hz : |z| ≤ 1/2) :
    HasDerivAt (rem₂ q) (rem₃ q z) z := by
  convert ((deriv_power (q-2) z hz).const_mul (q*(q-1))).sub_const (q*(q-1)) using 1
  · rfl
  · unfold rem₃
    rw [show q-2-1 = q-3 by ring]
    ring

/-- One bound for the third derivative over the whole rectangle. -/
private lemma third_bound (b : ℝ) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ q z, |q| ≤ b → |z| ≤ 1/2 → |rem₃ q z| ≤ D := by
  let S := Icc (-b) b ×ˢ Icc (-(1/2 : ℝ)) (1/2)
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℝ × ℝ => rem₃ p.1 p.2) S := by
    have hf : ContinuousOn (fun p : ℝ × ℝ => 1+p.2) S := by fun_prop
    have hg : ContinuousOn (fun p : ℝ × ℝ => p.1-3) S := by fun_prop
    have he := hf.rpow hg (by
      intro p hp
      have hlo : -(1/2:ℝ) ≤ p.2 := hp.2.1
      exact .inl (show 1+p.2 ≠ 0 by linarith only [hlo]))
    have hp : ContinuousOn (fun p : ℝ × ℝ => p.1*(p.1-1)*(p.1-2)) S := by fun_prop
    exact hp.mul he
  obtain ⟨m,hm⟩ := hc.bddAbove_image hcont.abs
  refine ⟨max b m,hb.trans_le (le_max_left _ _),?_⟩
  intro q z hq hz
  apply le_trans _ (le_max_right _ _)
  exact hm ⟨(q,z),⟨abs_le.mp hq,abs_le.mp hz⟩,rfl⟩

private lemma increment {f v : ℝ → ℝ}
    (hd : ∀ x, |x| ≤ 1/2 → HasDerivAt f (v x) x)
    {a b : ℝ} (hab : a < b) (ha : -(1/2) ≤ a) (hb : b ≤ 1/2) :
    ∃ t ∈ Ioo a b, f b - f a = v t * (b-a) := by
  have hd' : ∀ t ∈ Icc a b, HasDerivAt f (v t) t := fun t h =>
    hd t (abs_le.mpr ⟨ha.trans h.1,h.2.trans hb⟩)
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (hd' t ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f v hab hcont (fun x h =>
    hd' x ⟨h.1.le,h.2.le⟩)
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩

private lemma step {f v : ℝ → ℝ}
    (hd : ∀ x, |x| ≤ 1/2 → HasDerivAt f (v x) x)
    (h0 : f 0 = 0) {z : ℝ} (hz : |z| ≤ 1/2) :
    ∃ t, |t| ≤ |z| ∧ |f z| = |v t| * |z| := by
  rcases lt_trichotomy z 0 with h | h | h
  · obtain ⟨t,ht,he⟩ := increment hd h (abs_le.mp hz).1 (by norm_num)
    refine ⟨t,?_,?_⟩
    · rw [abs_of_neg ht.2,abs_of_neg h]
      exact neg_le_neg ht.1.le
    · rw [h0,zero_sub,zero_sub,mul_neg,neg_inj] at he
      rw [he,abs_mul]
  · exact ⟨0,by simp [h],by simp [h,h0]⟩
  · obtain ⟨t,ht,he⟩ := increment hd h (by norm_num) (abs_le.mp hz).2
    refine ⟨t,?_,?_⟩
    · rw [abs_of_pos ht.1,abs_of_pos h]
      exact ht.2.le
    · rw [h0,sub_zero,sub_zero] at he
      rw [he,abs_mul]

end PowerTaylor

open PowerTaylor in
theorem power_taylor (b : ℝ) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q z : ℝ), |q| ≤ b → |z| ≤ 1 / 2 →
      |(1+z)^q - (1 + q*z + (q*(q-1)/2)*z^2)| ≤ D * |z| * z^2 := by
  obtain ⟨D,hD,hbnd⟩ := third_bound b hb
  refine ⟨D,hD,?_⟩
  intro q z hq hz
  obtain ⟨x,hx,ex⟩ := step (deriv₀ q) (by simp [rem₀,Real.one_rpow]) hz
  obtain ⟨y,hy,ey⟩ := step (deriv₁ q) (by simp [rem₁,Real.one_rpow]) (hx.trans hz)
  obtain ⟨t,ht,et⟩ := step (deriv₂ q) (by simp [rem₂,Real.one_rpow]) (hy.trans (hx.trans hz))
  have hlast := hbnd q t hq (ht.trans (hy.trans (hx.trans hz)))
  change |rem₀ q z| ≤ _
  rw [ex,ey,et]
  calc
    _ ≤ D * |z| * |z| * |z| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul _ hx (abs_nonneg _) (by positivity)
      exact mul_le_mul hlast (hy.trans hx) (abs_nonneg _) hD.le
    _ = _ := by rw [mul_assoc (D * |z|), ← sq, sq_abs]

end LogMoment
end
