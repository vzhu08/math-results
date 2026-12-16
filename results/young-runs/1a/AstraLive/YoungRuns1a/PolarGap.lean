import AstraLive.YoungRuns1a.PolarSymbol

/-! Uniform positive coordinate bounds in the angular expansion.
Adapted from YoungRuns.OddPolarGap. -/
namespace YoungRuns1a
open Filter Set YoungRuns
open scoped Topology ContDiff
noncomputable section

theorem quadG_near :
    ∃ b : ℝ, 0 < b ∧ ∀ s u : ℝ, |s| < b → |u| < b →
      (quadG (0,0)).re / 2 ≤ (quadG (s,u)).re := by
  have hc : Continuous (fun p => (quadG p).re) :=
    Complex.continuous_re.comp quadG_smooth.continuous
  obtain ⟨b,hb,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0,0)))
    _ (half_pos quadG_pos)
  refine ⟨b,hb,fun s u hs hu => ?_⟩
  have he := h (x := (s,u)) (by simpa [Prod.dist_eq, Real.dist_eq] using And.intro hs hu)
  rw [Real.dist_eq] at he
  linarith [(abs_lt.mp he).1]

def polarGapG (ρ : ℝ) := min (4:ℝ) (polarCG ρ) / 4

theorem polarGapG_pos {ρ : ℝ} (hp : 0 < ρ) : 0 < polarGapG ρ :=
  div_pos (lt_min (by norm_num : (0:ℝ) < 4) (polarCG_pos hp)) (by norm_num)

structure SmallCircleG (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lower : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2*polarGapG ρ ≤ (slopeG s).re ∧
    ∀ r : ℝ, |r| ≤ 1 → ∀ w ∈ Icc (0 : ℝ) 1, 2*polarGapG ρ ≤ (polarQG ρ (s,r,w)).re

theorem smallCircleG : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), SmallCircleG ρ := by
  obtain ⟨b,hb,hq⟩ := quadG_near
  have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), (4:ℝ) / 2 < (slopeG s).re := by
    have hc := (Complex.continuous_re.comp slopeG_smooth.continuous).tendsto 0
    rw [Function.comp_apply, slopeG_zero, Complex.re_ofNat] at hc
    exact (hc.eventually (lt_mem_nhds (half_lt_self (by norm_num : (0:ℝ) < 4)))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with ρ hρ
  refine ⟨hρ.1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb,hd] with s hs hs'
  constructor
  · unfold polarGapG
    linarith [min_le_left (4:ℝ) (polarCG ρ)]
  intro r hr w _
  have ha (i : Fin 3) :
      (quadG (0,0)).re / 2 ≤ (quadG (s,r * bearing ρ i w)).re := by
    apply hq s _ (by rw [abs_of_pos hs.1]; exact hs.2)
    rw [abs_mul, bearing, abs_mul, abs_of_pos hρ.1]
    have hl := mul_le_mul_of_nonneg_left (ray_bound i w) hρ.1.le
    exact (mul_le_of_le_one_left (by have := hρ.1; positivity) hr).trans_lt
      (hl.trans_lt (by linarith [hρ.2]))
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (ha i) (sq_nonneg (bearing ρ i w)))
  rw [← Finset.sum_mul, bearing_square] at hl
  simp only [polarQG, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply le_trans _ hl
  unfold polarGapG
  have hmin := min_le_right (4:ℝ) (polarCG ρ)
  unfold polarCG at *
  linarith

variable {ρ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def SmallCircleG.angular (h : SmallCircleG ρ)
    (N : ℝ × ℝ × ℝ → E) (hN : ContDiff ℝ ∞ N) : AngularData E where
  D := slopeG
  Q := polarQG ρ
  N := N
  smD := slopeG_smooth
  smQ := polarQG_smooth ρ
  smN := hN
  k := polarGapG ρ
  hk := polarGapG_pos h.pos
  gap := h.lower


def integralG (ρ : ℝ) (N : ℝ × ℝ × ℝ → E) (s : ℝ) :=
  ∫ r in (0 : ℝ)..1, r^7 • bothRays (fun p =>
    (lambda s (chartPoint ρ p.1 p.2.2))⁻¹ • N (s,p.1,p.2.2)) (r,0)

theorem SmallCircleG.radialInput (h : SmallCircleG ρ) {N : ℝ × ℝ × ℝ → E}
    (hN : ContDiff ℝ ∞ N) {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0 : ℝ), U s = g s + integralG ρ N s) :
    RadialInput U (polarCG ρ) (4:ℝ) (∫ w in (0 : ℝ)..1, N (0,0,w)) := by
  apply (h.angular N hN).radialInput (by norm_num : (0:ℝ) < 4).le (by simp [angular,slopeG_zero])
    (fun w _ => polarQG_zero ρ w) hg
  filter_upwards [he, Icc_mem_nhdsGE (by norm_num : (0:ℝ) < 1/2)] with s he' hs
  rw [he']
  simp only [integralG, AngularData.density, angularLambdaG_eq ρ hs]
  rfl

end
end YoungRuns1a
