import AstraLive.OddPolarSymbol
import AstraLive.AngularFormula

/-! Uniform gap in both scaled coordinates on all small H disks. -/
noncomputable section
namespace YoungRuns

open Filter Set
open scoped Topology ContDiff

theorem quadH_near :
    ∃ b : ℝ, 0 < b ∧ ∀ s u : ℝ, |s| < b → |u| < b →
      (quadH (0,0)).re / 2 ≤ (quadH (s,u)).re := by
  have hc : Continuous (fun p => (quadH p).re) :=
    Complex.continuous_re.comp quadH_smooth.continuous
  obtain ⟨b,hb,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0,0)))
    _ (half_pos quadH_pos)
  refine ⟨b,hb,fun s u hs hu => ?_⟩
  have he := h (x := (s,u)) (by simpa [Prod.dist_eq, Real.dist_eq] using And.intro hs hu)
  rw [Real.dist_eq] at he
  linarith [(abs_lt.mp he).1]

def polarGapH (ρ : ℝ) := min angularSlopeH (polarCH ρ) / 4

theorem polarGapH_pos {ρ : ℝ} (hp : 0 < ρ) : 0 < polarGapH ρ :=
  div_pos (lt_min angularSlopeH_pos (polarCH_pos hp)) (by norm_num)

structure SmallCircleH (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lower : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2*polarGapH ρ ≤ (slopeH s).re ∧
    ∀ r : ℝ, |r| ≤ 1 → ∀ w ∈ Icc (0 : ℝ) 1, 2*polarGapH ρ ≤ (polarQH ρ (s,r,w)).re

theorem smallCircleH : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), SmallCircleH ρ := by
  obtain ⟨b,hb,hq⟩ := quadH_near
  have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), angularSlopeH / 2 < (slopeH s).re := by
    have hc := (Complex.continuous_re.comp slopeH_smooth.continuous).tendsto 0
    rw [Function.comp_apply, slopeH_zero, Complex.ofReal_re] at hc
    exact (hc.eventually (lt_mem_nhds (half_lt_self angularSlopeH_pos))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT (half_pos hb)] with ρ hρ
  refine ⟨hρ.1, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb,hd] with s hs hs'
  constructor
  · unfold polarGapH
    linarith [min_le_left angularSlopeH (polarCH ρ)]
  intro r hr w _
  have ha (i : Fin 3) :
      (quadH (0,0)).re / 2 ≤ (quadH (s,r * bearing ρ i w)).re := by
    apply hq s _ (by rw [abs_of_pos hs.1]; exact hs.2)
    rw [abs_mul, bearing, abs_mul, abs_of_pos hρ.1]
    have hl := mul_le_mul_of_nonneg_left (ray_bound i w) hρ.1.le
    exact (mul_le_of_le_one_left (by have := hρ.1; positivity) hr).trans_lt
      (hl.trans_lt (by linarith [hρ.2]))
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (ha i) (sq_nonneg (bearing ρ i w)))
  rw [← Finset.sum_mul, bearing_square] at hl
  simp only [polarQH, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply le_trans _ hl
  unfold polarGapH
  have hmin := min_le_right angularSlopeH (polarCH ρ)
  unfold polarCH at *
  linarith

variable {ρ : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def SmallCircleH.angular (h : SmallCircleH ρ)
    (N : ℝ × ℝ × ℝ → E) (hN : ContDiff ℝ ∞ N) : AngularData E where
  D := slopeH
  Q := polarQH ρ
  N := N
  smD := slopeH_smooth
  smQ := polarQH_smooth ρ
  smN := hN
  k := polarGapH ρ
  hk := polarGapH_pos h.pos
  gap := h.lower


def integralH (ρ : ℝ) (N : ℝ × ℝ × ℝ → E) (s : ℝ) :=
  ∫ r in (0 : ℝ)..1, r^7 • bothRays (fun p =>
    (angularLambdaH ρ s p.1 p.2.2)⁻¹ • N (s,p.1,p.2.2)) (r,0)

theorem SmallCircleH.radialInput (h : SmallCircleH ρ) {N : ℝ × ℝ × ℝ → E}
    (hN : ContDiff ℝ ∞ N) {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0 : ℝ), U s = g s + integralH ρ N s) :
    RadialInput U (polarCH ρ) angularSlopeH (∫ w in (0 : ℝ)..1, N (0,0,w)) := by
  apply (h.angular N hN).radialInput angularSlopeH_pos.le slopeH_zero
    (fun w _ => polarQH_zero ρ w) hg
  filter_upwards [he, Icc_mem_nhdsGE criticalH_positive] with s he' hs
  rw [he']
  simp only [integralH, AngularData.density, angularLambdaH_eq ρ hs]
  rfl

variable [CompleteSpace E]

theorem SmallCircleH.expansion (h : SmallCircleH ρ) {N : ℝ × ℝ × ℝ → E}
    (hN : ContDiff ℝ ∞ N) {g : ℝ → E} (hg : ContDiff ℝ ∞ g) :
    ∃ a b, SingleExpansion (fun s => g s + integralH ρ N s) a b ∧
      (∀ i, i < 3 → b i = 0) ∧
      b 3 = (angularSlopeH^3 / (polarCH ρ)^4) • (∫ w in (0 : ℝ)..1, N (0,0,w)) ∧
      a 0 = g 0 + integralH ρ N 0 :=
  (h.radialInput hN hg (Eventually.of_forall fun _ => rfl)).expansion (polarCH_pos h.pos)

end YoungRuns
