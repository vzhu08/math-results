import AstraLive.OddAngularMass

/-! Angular integration of the two alternating factors in the H kernel. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : ℝ} {j : ℝ → ℝ} {A : ℝ × ℝ × ℝ → E} {B : ℝ × ℝ × ℝ → ℂ}

def polarWaveH (ρ : ℝ) (j : ℝ → ℝ) (A : ℝ × ℝ × ℝ → E)
    (B : ℝ × ℝ × ℝ → ℂ) (s : ℝ) :=
  ∫ r in (0 : ℝ)..1, r • j (r^2) • bothRays (fun p =>
    (angularLambdaH ρ s p.1 p.2.2)⁻¹ •
      (-B (angles ρ s p.1 p.2.2)) • A (angles ρ s p.1 p.2.2)) (r,0)

omit [CompleteSpace E] in
private theorem radial_powers (r x a l : ℝ) (b z : ℂ) (u : E) (hx : x^2 = r^2) :
    r • l • z • (-(x^3*a) • b) • ((x^3*a) • u) =
      r^7 • z • a^2 • l • (-b) • u := by
  have hn : (x : ℂ)^6 = (r : ℂ)^6 := by
    have hx' : (x : ℂ)^2 = (r : ℂ)^2 := by exact_mod_cast hx
    rw [show 6 = 2*3 by decide, pow_mul, pow_mul, hx']
  simp only [← Complex.coe_smul, smul_eq_mul, ← mul_smul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  ring_nf
  rw [hn]
  ring

theorem polarWaveH_factor (ρ : ℝ) (j : ℝ → ℝ) (ha : WallZeros A) (hb : WallZeros B)
    (s : ℝ) : polarWaveH ρ j A B s = integralH ρ (waveNumerator ρ j A B) s := by
  have he (r x w : ℝ) (hx : x^2 = r^2) :
      r • j (r^2) • (angularLambdaH ρ s x w)⁻¹ •
        (-B (angles ρ s x w)) • A (angles ρ s x w) =
      r^7 • (angularLambdaH ρ s x w)⁻¹ • waveNumerator ρ j A B (s,x,w) := by
    rw [ha.on_ray, hb.on_ray]
    simp only [waveNumerator, hx, ← neg_smul]
    exact radial_powers r x _ _ _ _ _ hx
  unfold polarWaveH integralH bothRays
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w _
  dsimp only
  simp only [smul_add, he r r w rfl, he r (-r) w (neg_sq r)]

theorem SmallCircleH.wave_input (h : SmallCircleH ρ)
    (hj : ContDiff ℝ ∞ j) (ha : WallZeros A) (hb : WallZeros B)
    {u : E} {v : ℂ} (hu : quotientWalls A (0,0,0) = Complex.I • u)
    (hv : quotientWalls B (0,0,0) = Complex.I * v)
    {U g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ s in 𝓝[≥] (0 : ℝ), U s = g s + polarWaveH ρ j A B s) :
    RadialInput U (polarCH ρ) angularSlopeH
      ((((angularMass ρ * j 0 : ℝ) : ℂ) * v) • u) := by
  rw [← waveNumerator_lead ρ j hu hv]
  apply h.radialInput (waveNumerator_smooth ρ hj ha hb) hg
  filter_upwards [he] with s hs
  rw [hs, polarWaveH_factor ρ j ha hb]

end YoungRuns
