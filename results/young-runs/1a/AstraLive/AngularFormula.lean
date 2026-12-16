import AstraLive.AngularBulk

noncomputable section
namespace YoungRuns.AngularData

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : AngularData E) {s : ℝ}

theorem inner_relation (h : P.GapAt s) (hs : s ∈ Ioo (0 : ℝ) 1)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    P.density s (Real.sqrt s * y) = Real.sqrt s ^ 5 • P.innerPart (Real.sqrt s,y) := by
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs.1
  have ht₁ : t ≤ 1 := Real.sqrt_le_one.mpr hs.2.le
  have ht₂ : t^2 = s := Real.sq_sqrt hs.1.le
  have he (x : ℝ) (hx : x^2 = s) (hx' : |x| ≤ 1) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
      (t*y)^7 • P.bulk s (x*y,0,w) = t^5 • P.innerFn (x,y,w) := by
    have hxy : |x*y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hy.1]
      exact (mul_le_of_le_one_left hy.1 hx').trans hy.2
    have hq : 0 ≤ (P.Q (s,x*y,w)).re := le_trans (by have := P.hk; positivity) (h.2 _ hxy w hw)
    have hg : 2*P.k ≤ (P.D s + ((y^2 : ℝ) : ℂ) * P.Q (s,x*y,w)).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact h.1.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq))
    have hmul : P.denom s (x*y) w =
        (s : ℂ) * (P.D s + ((y^2 : ℝ) : ℂ) * P.Q (s,x*y,w)) := by
      rw [denom, mul_pow, hx, Complex.ofReal_mul, mul_add, mul_assoc]
    simp only [bulk, innerFn, hx, regularInverse_eq P.hk hg, hmul, mul_inv, mul_smul,
      ← Complex.ofReal_inv, Complex.coe_smul]
    rw [← mul_smul, ← mul_smul, show (t*y)^7 * s⁻¹ = t^5 * y^7 by rw [← ht₂]; field_simp]
  unfold density innerPart bothRays
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w hw
  have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
  dsimp only
  rw [smul_add, smul_add, ← neg_mul, he t ht₂ (by rw [abs_of_pos ht]; exact ht₁) _ hw',
    he (-t) (by rw [neg_sq, ht₂]) (by rw [abs_neg, abs_of_pos ht]; exact ht₁) _ hw']

theorem at_zero
    (hq : ∀ r : ℝ, |r| ≤ 1 → ∀ w ∈ Icc (0 : ℝ) 1, 2*P.k ≤ (P.Q (0,r,w)).re)
    (r : ℝ) (hr : r ∈ Icc 0 1) :
    P.density 0 r = r^5 • P.outer (r,0) := by
  have h₁ : |r| ≤ 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have h₂ : |-r| ≤ 1 := by rwa [abs_neg]
  by_cases hz : r = 0
  · simp [hz,density]
  have he (x : ℝ) (hx : |x| ≤ 1) (hx' : x^2 = r^2) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
      r^7 • P.bulk 0 (x,0,w) = r^5 • P.outerFn (x,0,w) := by
    simp only [bulk, denom, outerFn, mul_zero, Complex.ofReal_zero, zero_mul,
      zero_add, regularInverse_eq P.hk (hq x hx w hw), hx', mul_inv, mul_smul,
      ← Complex.ofReal_inv, Complex.coe_smul]
    rw [← mul_smul, show r^7 * (r^2)⁻¹ = r^5 by field_simp]
  unfold density outer bothRays
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w hw
  have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
  dsimp only
  rw [smul_add, smul_add, he r h₁ rfl w hw', he (-r) h₂ (neg_sq _) w hw']

theorem gap_zero (r : ℝ) (hr : |r| ≤ 1) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    2*P.k ≤ (P.Q (0,r,w)).re := by
  have hQ := P.smQ.continuous
  have hc : Continuous (fun s => (P.Q (s,r,w)).re) := by fun_prop
  exact ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (P.gap.mono fun _ h => h.2 r hr w hw)

/-- A smooth amplitude multiplying r⁷ over the quadratic denominator
produces the required chart on the actual nonnegative parameter germ. -/
theorem radialInput {c d : ℝ} (hd : 0 ≤ d) (hD : P.D 0 = (d : ℂ))
    (hQ : ∀ w ∈ Icc (0 : ℝ) 1, P.Q (0,0,w) = (c : ℂ))
    {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0 : ℝ), U s = g s + ∫ r in (0 : ℝ)..1, P.density s r) :
    RadialInput U c d P.leading := by
  have hc := P.gap_zero 0 (by norm_num) 0 ⟨le_rfl,zero_le_one⟩
  rw [hQ 0 ⟨le_rfl,zero_le_one⟩, Complex.ofReal_re] at hc
  refine Or.inr ⟨P.density,g,P.outer,P.innerPart,hg,P.smooth_outer,P.smooth_innerPart,
    bothRays_even _,bothRays_even _,P.axis hc hd hD hQ,?_,?_⟩
  · filter_upwards [he.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self), P.gap,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s he' hs hs'
    exact ⟨he', P.density_continuous hs hs'.1,fun _ hr => P.outer_relation hs hs'.1 hr,
      fun _ hy => P.inner_relation hs hs' hy⟩
  · rw [he.self_of_nhdsWithin (by simp)]
    congr 1
    apply intervalIntegral.integral_congr
    exact fun r hr => P.at_zero P.gap_zero r (by simpa using hr)

end YoungRuns.AngularData
