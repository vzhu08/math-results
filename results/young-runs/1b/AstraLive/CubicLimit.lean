import AstraLive.CubicTrace
import AstraLive.OddWaveAngles

/-! Match the formal cubic coefficient with a limit along the unit
circle. The existence of the divided limit forces all lower terms out. -/
noncomputable section
namespace YoungRuns
open Filter Topology

namespace Cubic
variable {α : Type*} {l : Filter α} [l.NeBot] {u h : α → ℂ} {v : ℂ}

theorem remove_constant (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ x in l, u x ≠ 0)
    (hh : Tendsto h l (𝓝 v)) {a : ℂ} {g : α → ℂ} {b : ℂ} (hg : Tendsto g l (𝓝 b))
    (he : ∀ᶠ x in l, u x * h x = a + u x * g x) :
    ∀ᶠ x in l, h x = g x := by
  have hv := tendsto_nhds_unique ((hu.mul hh).congr' he)
    ((tendsto_const_nhds (x := a)).add (hu.mul hg))
  simp only [zero_mul, add_zero] at hv
  filter_upwards [he,hn] with x hx hx'
  rw [← hv, zero_add] at hx
  exact mul_left_cancel₀ hx' hx

theorem Tracks.limit {p : Cubic ℂ} {f : ℂ → ℂ} (hf : p.Tracks f)
    (hu : Tendsto u l (𝓝 0)) (hn : ∀ᶠ x in l, u x ≠ 0) (hh : Tendsto h l (𝓝 v))
    (he : ∀ᶠ x in l, u x ^ 3 * h x = f (u x)) : p.d = v := by
  obtain ⟨r,hr,hf⟩ := hf
  have hd := (tendsto_const_nhds (x := p.d)).add (hu.mul (hr.tendsto.comp hu))
  have hc := (tendsto_const_nhds (x := p.c)).add (hu.mul hd)
  have hb := (tendsto_const_nhds (x := p.b)).add (hu.mul hc)
  have he₁ := remove_constant hu hn (hu.mul (hu.mul hh)) (a := p.a) hb (by
    filter_upwards [he,hu.eventually hf] with x hx hx'
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_succ, hx, hx', eval]
    ring)
  have he₂ := remove_constant hu hn (hu.mul hh) (a := p.b) hc he₁
  have he₃ := remove_constant hu hn hh (a := p.c) hd he₂
  simpa using (tendsto_nhds_unique hd (hh.congr' he₃))

end Cubic

def unitOffset (x : ℝ) := phase x - 1

theorem offset_limit : Tendsto unitOffset (𝓝[≠] 0) (𝓝 0) := by
  simpa using! ((phase_smooth.continuous.tendsto 0).sub
    (tendsto_const_nhds (x := (1 : ℂ)))).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))

theorem offset_rate :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * unitOffset x) (𝓝[≠] 0) (𝓝 Complex.I) := by
  have hd : HasDerivAt phase Complex.I 0 := by
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
    simpa [phase] using! (hc.mul_const Complex.I).cexp
  apply (hasDerivAt_iff_tendsto_slope.mp hd).congr
  intro x
  rw [slope_def_module, sub_zero, phase_zero, ← Complex.coe_smul, Complex.ofReal_inv,
    smul_eq_mul, unitOffset]

theorem offset_ne : ∀ᶠ x in 𝓝[≠] 0, unitOffset x ≠ 0 := by
  filter_upwards [offset_rate.eventually_ne Complex.I_ne_zero] with x hx
  exact right_ne_zero_of_mul hx

theorem Cubic.Tracks.angle {p : Cubic ℂ} {f : ℂ → ℂ} {v : ℂ} (hf : p.Tracks f)
    (h : Tendsto (fun x : ℝ => (x^3)⁻¹ • f (unitOffset x)) (𝓝[≠] 0) (𝓝 (-Complex.I * v))) :
    p.d = v := by
  have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have hh := h.div (offset_rate.pow 3) (pow_ne_zero _ Complex.I_ne_zero)
  rw [hi, mul_div_cancel_left₀ _ (neg_ne_zero.mpr Complex.I_ne_zero)] at hh
  apply hf.limit offset_limit offset_ne hh
  filter_upwards [offset_ne, self_mem_nhdsWithin] with x hu hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  simp only [Pi.div_apply]
  rw [← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp

theorem waveJet_eq_cubic {F : AngularPoint → ℂ} {p : Cubic ℂ} {f : ℂ → ℂ}
    (hw : WallZeros F) (hf : p.Tracks f)
    (he : ∀ᶠ x in 𝓝[≠] 0, F (0,x,0) = f (unitOffset x)) : waveJet F = p.d := by
  apply Eq.symm
  apply hf.angle
  refine (waveJet_limit hw).congr' ?_
  filter_upwards [he] with x hx
  rw [hx]

end YoungRuns
