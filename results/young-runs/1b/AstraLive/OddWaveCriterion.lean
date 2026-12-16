import AstraLive.OddPolarWave
import AstraLive.OddChartReduction

/-! A polar integral criterion for the original tableau count.
The spectral denominator, nonzero angular mass, full expansions,
weighted lifts and inversion are all consequences of the data below. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

abbrev AngularPoint := ℝ × ℝ × ℝ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def waveJet (A : AngularPoint → E) := (-Complex.I) • quotientWalls A (0,0,0)

theorem waveJet_spec (A : AngularPoint → E) :
    quotientWalls A (0,0,0) = Complex.I • waveJet A := by
  rw [waveJet, ← mul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem waveJet_limit [CompleteSpace E] {A : AngularPoint → E} (ha : WallZeros A) :
    Tendsto (fun x : ℝ => (x^3)⁻¹ • A (0,x,0)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • waveJet A)) := by
  have hc : Continuous (fun x : ℝ => -quotientWalls A (0,x,0)) := by
    have h := ha.smooth_quotient.continuous
    fun_prop
  rw [neg_smul, ← waveJet_spec]
  apply ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  rw [ha.factor 0 x 0, show wallProduct x 0 = -(x^3) by unfold wallProduct; ring,
    neg_smul, smul_neg, inv_smul_smul₀ (pow_ne_zero 3 hx')]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure HWaveModel (embed : V →ₗ[ℂ] Lattice) (o e : V) where
  W : ℕ → Operator
  inj : Function.Injective embed
  range : ∀ x, (∀ m, x ∈ Set.range (W m)) → x ∈ Set.range embed
  K : ℝ → V → Lattice
  T : V → V
  bij : Function.Bijective T
  zero : ∀ y, localKernelH 0 (K 0 y) = embed (T y)
  ρ : ℝ
  small : SmallCircleH ρ
  j : ℝ → ℝ
  smooth : ContDiff ℝ ∞ j
  center : 0 < j 0
  field : V → AngularPoint → ℂ
  error : AngularPoint → Lattice
  walls : ∀ x, WallZeros (field x)
  localized : WallZeros error
  paired : ∀ x y, ∃ g, ContDiff ℝ ∞ g ∧ ∀ᶠ s in 𝓝[≥] (0 : ℝ),
    flipTest (embed x) (K s y) = g s + polarWaveH ρ j (field x) (field y) s
  product : ∀ y, ∃ g, ContDiff ℝ ∞ g ∧ ∀ᶠ s in 𝓝[≥] (0 : ℝ),
    localKernelH s (K s y) = g s + polarWaveH ρ j error (field y) s
  weighted : ∀ m y, ∃ g F, ContDiff ℝ ∞ g ∧ WallZeros F ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
    localKernelH s (K s y) = W m (g s + polarWaveH ρ j F (field y) s)
  mass_eq : embed o = mass
  error_eq : waveJet error = embed e
  origin : waveJet (field o) = (cornerOriginH : ℂ)
  pairing : waveJet (field e) = (cornerPairingH : ℂ)
  tail : ∃ b, embed e = tailDifference b ∧ ‖b‖^2 ≤ cornerTailSqH

variable {embed : V →ₗ[ℂ] Lattice} {o e : V}

def HWaveModel.charts (M : HWaveModel embed o e) :
    WaveCharts embed (latticeTest embed) localKernelH M.K o e (fun x => waveJet (M.field x)) where
  W := M.W
  inj := M.inj
  range := M.range
  T := M.T
  bij := M.bij
  zero := M.zero
  c := polarCH M.ρ
  d := angularSlopeH
  amp := ((angularMass M.ρ * M.j 0 : ℝ) : ℂ)
  hc := polarCH_pos M.small.pos
  hd := angularSlopeH_pos
  ha := Complex.ofReal_ne_zero.mpr (mul_pos (angularMass_pos M.small.pos) M.center).ne'
  input x := waveJet (M.field x)
  ho := by
    rw [M.origin]
    exact Complex.ofReal_ne_zero.mpr (lt_trans (by norm_num) corner_bounds_H.1.1).ne'
  paired x y := by
    obtain ⟨g,hg,he⟩ := M.paired x y
    have h := M.small.wave_input M.smooth (M.walls x) (M.walls y)
      (waveJet_spec _) (v := waveJet (M.field y)) (waveJet_spec _) hg he
    rw [smul_eq_mul, mul_comm _ (waveJet (M.field x))] at h
    exact h
  product y := by
    obtain ⟨g,hg,he⟩ := M.product y
    have h := M.small.wave_input M.smooth M.localized (M.walls y)
      (waveJet_spec _) (v := waveJet (M.field y)) (waveJet_spec _) hg he
    rw [M.error_eq] at h
    exact h
  weights y m := by
    obtain ⟨g,F,hg,hF,he⟩ := M.weighted m y
    refine ⟨fun s => g s + polarWaveH M.ρ M.j F (M.field y) s,
      (((angularMass M.ρ * M.j 0 : ℝ) : ℂ) * waveJet (M.field y)) • waveJet F,
      ?_, EventuallyEq.symm he⟩
    exact M.small.wave_input M.smooth hF (M.walls y) (waveJet_spec _)
      (v := waveJet (M.field y)) (waveJet_spec _) hg (Eventually.of_forall fun _ => rfl)

theorem conjecture1b_of_polar_waves (M : HWaveModel embed o e) : Conjecture1b :=
  conjecture1b_of_charts M.charts M.mass_eq M.origin M.pairing M.tail

end YoungRuns
