import AstraLive.AngularSmooth

/-! The actual angular denominator is s D(s) + r² Q(s,r,w).
Its two rescalings have real part bounded away from zero. -/
noncomputable section
namespace YoungRuns.AngularData

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : AngularData E) {s : ℝ}

def denom (s r w : ℝ) :=
  (s : ℂ) * P.D s + ((r^2 : ℝ) : ℂ) * P.Q (s,r,w)

def bulk (s : ℝ) (p : ℝ × ℝ × ℝ) :=
  (P.denom s p.1 p.2.2)⁻¹ • P.N (s,p.1,p.2.2)

def density (s r : ℝ) := r^7 • bothRays (P.bulk s) (r,0)

def GapAt (s : ℝ) : Prop :=
  2*P.k ≤ (P.D s).re ∧ ∀ r : ℝ, |r| ≤ 1 → ∀ w ∈ Icc (0 : ℝ) 1, 2*P.k ≤ (P.Q (s,r,w)).re

theorem denom_gap (h : P.GapAt s) (hs : 0 < s) {r w : ℝ} (hr : |r| ≤ 1)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    2*(P.k*s) ≤ (P.denom s r w).re := by
  have hq := h.2 r hr w hw
  have hnn : 0 ≤ (P.Q (s,r,w)).re := le_trans (by have := P.hk; positivity) hq
  simp only [denom, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith [mul_nonneg (sq_nonneg r) hnn, mul_le_mul_of_nonneg_left h.1 hs.le]

theorem density_continuous (h : P.GapAt s) (hs : 0 < s) :
    ContinuousOn (P.density s) (Icc 0 1) := by
  let J (p : ℝ × ℝ × ℝ) :=
    regularInverse (P.k*s) (P.denom s p.1 p.2.2) • P.N (s,p.1,p.2.2)
  have hk := mul_pos P.hk hs
  have hi := smooth_regularInverse hk
  have hQ := P.smQ
  have hN := P.smN
  have hj : ContDiff ℝ ∞ J := by unfold J denom; fun_prop
  have hc : Continuous (fun r : ℝ => r^7 • bothRays J (r,0)) :=
    (continuous_id.pow 7).smul ((smooth_bothRays hj).continuous.comp
      (continuous_id.prodMk continuous_const))
  refine hc.continuousOn.congr ?_
  intro r hr
  have he (w : ℝ) := P.denom_gap (w := w) h hs (show |r| ≤ 1 by rw [abs_of_nonneg hr.1]; exact hr.2)
  have he' (w : ℝ) := P.denom_gap (w := w) h hs (show |-r| ≤ 1 by rw [abs_neg, abs_of_nonneg hr.1]; exact hr.2)
  unfold density bothRays
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro w hw
  have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
  simp only [J, bulk, regularInverse_eq hk (he w hw'), regularInverse_eq hk (he' w hw')]

theorem outer_relation (h : P.GapAt s) (hs : 0 < s) {r : ℝ}
    (hr : r ∈ Icc (Real.sqrt s) 1) :
    P.density s r = r^5 • P.outer (r,s/r^2) := by
  have hp := (Real.sqrt_pos.mpr hs).trans_le hr.1
  have ht : 0 ≤ s/r^2 := by positivity
  have hq (x : ℝ) (hx : x ∈ ({r,-r} : Set ℝ)) :
      x^2 = r^2 ∧ |x| ≤ 1 := by
    rcases hx with hx | hx
    · subst x; simp [abs_of_pos hp, hr.2]
    · change x = -r at hx
      subst x
      simp [abs_of_pos hp, hr.2]
  have he : bothRays (P.bulk s) (r,0) =
      (r^2)⁻¹ • bothRays P.outerFn (r*1,s/r^2) := by
    apply bothRays_smul
    intro x hx w hw
    obtain ⟨hx₂,hx₁⟩ := hq x hx
    have hD : 0 ≤ (P.D s).re := le_trans (by have := P.hk; positivity) h.1
    have hg : 2*P.k ≤ (((s/r^2 : ℝ) : ℂ) * P.D s + P.Q (s,x,w)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact (h.2 x hx₁ w hw).trans (le_add_of_nonneg_left (mul_nonneg ht hD))
    have hmul : P.denom s x w =
        ((r^2 : ℝ) : ℂ) * (((s/r^2 : ℝ) : ℂ) * P.D s + P.Q (s,x,w)) := by
      rw [denom, hx₂, mul_add, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ s (pow_ne_zero 2 hp.ne')]
    simp only [bulk, outerFn, mul_one, hx₂, mul_div_cancel₀ s (pow_ne_zero 2 hp.ne'),
      regularInverse_eq P.hk hg, hmul, mul_inv, mul_smul, ← Complex.ofReal_inv, Complex.coe_smul]
  rw [density, he, mul_one, ← mul_smul, show r^7 * (r^2)⁻¹ = r^5 by field_simp]
  rfl

end YoungRuns.AngularData
