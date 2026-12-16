import AstraLive.EvenRadial

/-! Split a polar integral at sqrt(s). The outer formula uses v=s/r².
The inner formula uses t=sqrt(s), w=r/t. All smoothness in this file
is with respect to signed real coordinates. -/
noncomputable section
namespace YoungRuns

open Set Filter intervalIntegral
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def innerRegular (g : ℝ → E) (G : ℝ × ℝ → E) (t : ℝ) :=
  g (t^2) + t^6 • ∫ w in (0 : ℝ)..1, G (t,w)

omit [CompleteSpace E] in
theorem smooth_innerRegular {g : ℝ → E} {G : ℝ × ℝ → E}
    (hg : ContDiff ℝ ∞ g) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (innerRegular g G) :=
  (hg.comp (contDiff_id.pow 2)).add ((contDiff_id.pow 6).smul
    (smooth_integrate_unit (f := fun t w => G (t,w)) hG))

omit [CompleteSpace E] in
theorem even_innerRegular (g : ℝ → E) {G : ℝ × ℝ → E}
    (he : ∀ t w, G (-t,w) = G (t,w)) (t : ℝ) :
    innerRegular g G (-t) = innerRegular g G t := by
  simp [innerRegular, he, (show Even 6 from ⟨3,rfl⟩).neg_pow]

omit [CompleteSpace E] in
theorem polar_split {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (u g : ℝ → E) (F G : ℝ × ℝ → E) (hu : ContinuousOn u (Icc 0 1))
    (hout : ∀ r ∈ Icc (Real.sqrt s) 1, u r = r^5 • F (r,s/r^2))
    (hin : ∀ w ∈ Icc (0 : ℝ) 1, u (Real.sqrt s * w) = Real.sqrt s ^ 5 • G (Real.sqrt s,w)) :
    g s + (∫ r in (0 : ℝ)..1, u r) = outerRadial F (innerRegular g G) s := by
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs.1
  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hs.2.le
  have ht2 : t^2 = s := Real.sq_sqrt hs.1.le
  have h₁ : (∫ r in (0 : ℝ)..t, u r) = t^6 • ∫ w in (0 : ℝ)..1, G (t,w) := by
    have he : (∫ w in (0 : ℝ)..1, u (t*w)) = ∫ w in (0 : ℝ)..1, t^5 • G (t,w) :=
      integral_congr (fun w hw => hin w (by simpa using hw))
    have hr := smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) u t
    rw [mul_zero, mul_one, he, intervalIntegral.integral_smul, ← mul_smul] at hr
    rw [← hr, pow_succ' t 5]
  have h₂ : (∫ r in t..1, u r) = mellin (radialWeight 6 (squareY F)) t := by
    apply integral_congr
    intro r hr
    rw [uIcc_of_le ht1] at hr
    have hr' : r ≠ 0 := (ht.trans_le hr.1).ne'
    dsimp only [radialWeight, squareY]
    rw [hout r hr, div_pow, ht2, ← mul_smul, pow_succ' r 5, inv_mul_cancel_left₀ hr']
  have hleft : ContinuousOn u (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact hu.mono (Icc_subset_Icc_right ht1)
  have hright : ContinuousOn u (uIcc t 1) := by
    rw [uIcc_of_le ht1]
    exact hu.mono (Icc_subset_Icc_left ht.le)
  rw [← integral_add_adjacent_intervals hleft.intervalIntegrable hright.intervalIntegrable,
    h₁, h₂, ← add_assoc]
  unfold outerRadial innerRegular
  rw [Real.sq_sqrt hs.1.le]


/-- Integral data from the two nonsingular coordinate systems. The
axis relation is for the angular integral before the radial Jacobian. -/
def PolarChart (U : ℝ → E) (c d : ℝ) (v : E) : Prop :=
  ∃ (u : ℝ → ℝ → E) (g : ℝ → E) (F G : ℝ × ℝ → E),
    ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
    (∀ r y, F (-r,y) = F (r,y)) ∧ (∀ t w, G (-t,w) = G (t,w)) ∧
    AxisRelation F c d v ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), U s = g s + (∫ r in (0 : ℝ)..1, u s r) ∧
      ContinuousOn (u s) (Icc 0 1) ∧
      (∀ r ∈ Icc (Real.sqrt s) 1, u s r = r^5 • F (r,s/r^2)) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, u s (Real.sqrt s * w) = Real.sqrt s ^ 5 • G (Real.sqrt s,w))) ∧
    U 0 = g 0 + fromParam (fun r => r^5 • F (r,0)) 0

theorem PolarChart.expansion {U : ℝ → E} {c d : ℝ} {v : E}
    (hu : PolarChart U c d v) (hc : 0 < c) :
    ∃ a b, SingleExpansion U a b ∧ (∀ i, i < 3 → b i = 0) ∧
      b 3 = (d^3 / (2*c^4)) • v ∧ a 0 = U 0 := by
  obtain ⟨u,g,F,G,hg,hF,hG,he,hg',hax,hs,hz⟩ := hu
  obtain ⟨a,b,hex,hl,hb,ha⟩ := even_radial_expansion hF (smooth_innerRegular hg hG) he
    (even_innerRegular g hg') hc hax
  refine ⟨a,b,hex.congr ?_,hl,hb,?_⟩
  · filter_upwards [hs,Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s h ht
    rw [h.1]
    exact (polar_split ht _ _ _ _ h.2.1 h.2.2.1 h.2.2.2).symm
  · rw [ha, hz]
    simp [innerRegular]

end YoungRuns
