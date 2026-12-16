import AstraLive.CubicTrace
import AstraLive.YoungRuns1a.NormalizeData

/-! The generic limit argument is from lean1b CubicLimit.
Match the formal cubic coefficient with a limit along the unit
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

end YoungRuns

namespace YoungRuns1a
open Filter Topology YoungRuns

def turnRate : ℂ := 2 * Real.pi * Complex.I
def cubicRate : ℂ := turnRate ^ 3
def offset (x : ℝ) := phase 1 x - 1
def cutRay (x : ℝ) : Angle := (x,-x)
def joint (x : ℝ) : Local := (0,cutRay x)

theorem turnRate_ne : turnRate ≠ 0 := by
  unfold turnRate
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero

theorem cubicRate_ne : cubicRate ≠ 0 := pow_ne_zero _ turnRate_ne

theorem offset_limit : Tendsto offset (𝓝[≠] 0) (𝓝 0) := by
  have h : Continuous offset := (phase_smooth 1).continuous.sub continuous_const
  have ht := h.tendsto 0
  rw [show offset 0 = 0 by simp [offset,phase]] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem offset_rate :
    Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * offset x) (𝓝[≠] 0) (𝓝 turnRate) := by
  have hd : HasDerivAt (phase 1) turnRate 0 := by
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
    unfold phase
    simpa [turnRate] using! (hc.const_mul turnRate).cexp
  apply (hasDerivAt_iff_tendsto_slope.mp hd).congr
  intro x
  rw [slope_def_module, sub_zero, show phase 1 0 = 1 by simp [phase],
    ← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul, offset]

theorem offset_ne : ∀ᶠ x in 𝓝[≠] 0, offset x ≠ 0 := by
  filter_upwards [offset_rate.eventually_ne turnRate_ne] with x hx
  exact right_ne_zero_of_mul hx

theorem joint_limit : Tendsto joint (𝓝[≠] 0) (𝓝 0) := by
  have hc : Continuous joint := by unfold joint cutRay; fun_prop
  have ht := hc.tendsto 0
  rw [show joint 0 = 0 by simp [joint,cutRay]] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem cutRay_small {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[≠] 0, ‖cutRay x‖ ≤ 2*a := by
  have hu : Tendsto cutRay (𝓝[≠] 0) (𝓝 0) :=
    (continuous_snd.tendsto (0:Local)).comp joint_limit
  exact (hu.norm.eventually (gt_mem_nhds
    (show ‖(0:Angle)‖ < 2*a by rw [norm_zero]; positivity))).mono fun _ h => le_of_lt h

theorem cutRay_vand (x : ℝ) : vand (cutRay x) = x^3 := by
  simp only [vand,wallProduct,cutRay]
  ring

theorem cutRay_turn (x : ℝ) :
    X (cutRay x) = 1+offset x ∧ Y (cutRay x) = 1 ∧ Z (cutRay x) = (1+offset x)⁻¹ := by
  have hx : X (cutRay x) = 1+offset x := by
    simp [X,turn,mode,direction,step,freq,cutRay,phase,offset]
  have hz : Z (cutRay x) = (1+offset x)⁻¹ := by
    simp [Z,turn,mode,direction,step,freq,cutRay,phase,offset,Complex.exp_neg]
  refine ⟨hx,?_,hz⟩
  have h : X (cutRay x) * Y (cutRay x) * Z (cutRay x) = 1 := turn_product .xyz _
  rw [← hx] at hz
  have hn : X (cutRay x) ≠ 0 := turn_ne .xyz 0 _
  rw [hz,mul_right_comm,mul_inv_cancel₀ hn,one_mul] at h
  exact h

theorem cubic_limit {p : Cubic ℂ} {f : ℂ → ℂ} (hf : p.Tracks f)
    {v : ℂ} {g : ℝ → ℂ} (hg : Tendsto g (𝓝[≠] 0) (𝓝 v))
    (he : ∀ᶠ x : ℝ in 𝓝[≠] 0, (x : ℂ)^3 * g x = f (offset x)) :
    p.d = cubicRate⁻¹ * v := by
  have hh := hg.div (offset_rate.pow 3) cubicRate_ne
  rw [div_eq_inv_mul v] at hh
  apply hf.limit offset_limit offset_ne hh
  filter_upwards [offset_ne,he,self_mem_nhdsWithin] with x hu hx hx'
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'
  rw [← hx]
  simp only [Pi.div_apply]
  field_simp

end YoungRuns1a
