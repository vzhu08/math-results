import AstraLive.WaveNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! A two-variable integral along xy = s. Its two axes give regular
primitives, with an explicit logarithm at their intersection. -/
noncomputable section
namespace YoungRuns

open Set Filter intervalIntegral
open MeasureTheory (volume)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : ℝ}

def mellin (f : ℝ × ℝ → E) (s : ℝ) := ∫ x in s..1, x⁻¹ • f (x, s/x)

private theorem pos_seg (hs : 0 < s) (hs' : s ≤ 1) {x : ℝ} (hx : x ∈ uIcc s 1) :
    0 < x := by
  rw [uIcc_of_le hs'] at hx
  exact hs.trans_le hx.1

private theorem inv_integral (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ x in s..1, x⁻¹) = - Real.log s := by
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc s 1) :=
    continuousOn_id.inv₀ fun _ hx => (pos_seg hs hs' hx).ne'
  rw [integral_eq_sub_of_hasDerivAt (f := Real.log)
    (fun x hx => Real.hasDerivAt_log (pos_seg hs hs' hx).ne')
    (hc.intervalIntegrable), Real.log_one, zero_sub]

omit [CompleteSpace E] in
private theorem reflect_integral {g : ℝ → E} (hg : Continuous g) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ x in s..1, (s / x^2) • g (s/x)) = ∫ y in s..1, g y := by
  have hd : ∀ x ∈ uIcc s 1, HasDerivAt (fun t => s/t) (-(s/x^2)) x := by
    intro x hx
    have hx' := (pos_seg hs hs' hx).ne'
    simpa [neg_div, Pi.div_def] using (hasDerivAt_const x s).div (hasDerivAt_id' x) hx'
  have hc : ContinuousOn (fun x => -(s/x^2)) (uIcc s 1) :=
    (continuousOn_const.div (continuousOn_id.pow 2) (fun x hx =>
      pow_ne_zero 2 (pos_seg hs hs' hx).ne')).neg
  have h := integral_deriv_smul_comp hd hc hg
  simp only [Function.comp_apply, neg_smul, integral_neg, div_self hs.ne', div_one] at h
  rw [integral_symm s 1] at h
  exact neg_injective h

theorem mellin_step {f g : ℝ × ℝ → E} {a b : ℝ → E} {c : E}
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x y, f (x,y) = c + x • a x + y • b y + (x*y) • g (x,y))
    (hs : 0 < s) (hs' : s ≤ 1) :
    mellin f s = (-Real.log s) • c + (∫ x in s..1, a x) +
      (∫ y in s..1, b y) + s • mellin g s := by
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc s 1) :=
    continuousOn_id.inv₀ fun _ hx => (pos_seg hs hs' hx).ne'
  have hd : ContinuousOn (fun x => s/x) (uIcc s 1) :=
    continuousOn_const.div continuousOn_id fun _ hx => (pos_seg hs hs' hx).ne'
  have hc : IntervalIntegrable (fun x : ℝ => x⁻¹ • c) volume s 1 :=
    (hi.smul (continuousOn_const (c := c))).intervalIntegrable (μ := volume) (a := s) (b := 1)
  have hia := ha.intervalIntegrable s 1 (μ := volume)
  have hib : IntervalIntegrable (fun x => (s/x^2) • b (s/x)) volume s 1 :=
    ((continuousOn_const.div (continuousOn_id.pow 2) (fun x hx =>
      pow_ne_zero 2 (pos_seg hs hs' hx).ne')).smul (hb.comp_continuousOn hd)).intervalIntegrable
  have hig : IntervalIntegrable (fun x => s • (x⁻¹ • g (x,s/x))) volume s 1 :=
    (continuousOn_const.smul (hi.smul (hg.comp_continuousOn
      (continuousOn_id.prodMk hd)))).intervalIntegrable
  unfold mellin
  rw [← inv_integral hs hs', ← intervalIntegral.integral_smul_const, ← reflect_integral hb hs hs',
    ← intervalIntegral.integral_smul s, ← integral_add hc hia, ← integral_add (hc.add hia) hib,
    ← integral_add ((hc.add hia).add hib) hig]
  apply integral_congr
  intro x hx
  have hx' := (pos_seg hs hs' hx).ne'
  dsimp only
  rw [h, smul_add, smul_add, smul_add, inv_smul_smul₀ hx', smul_smul,
    smul_smul, smul_smul, show x⁻¹ * (s/x) = s/x^2 by field_simp,
    show x⁻¹ * (x*(s/x)) = s*x⁻¹ by field_simp]


omit [CompleteSpace E] in
theorem mellin_small {f : ℝ × ℝ → E} (hf : Continuous f) :
    Tendsto (fun s : ℝ => s • mellin f s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc 0 1 ×ˢ Icc 0 1))
  have hl : Tendsto (fun s : ℝ => s * (-Real.log s) * C) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((Complex.continuous_re.tendsto _).comp
      (x_mul_log_poly_zero Polynomial.X)).neg.mul (tendsto_const_nhds (x := C))
    simpa [Function.comp_def] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  rw [norm_smul, Real.norm_of_nonneg hs.1.le, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc s 1) :=
    continuousOn_id.inv₀ fun _ hx => (pos_seg hs.1 hs.2.le hx).ne'
  rw [← inv_integral hs.1 hs.2.le, ← intervalIntegral.integral_mul_const]
  apply norm_integral_le_of_norm_le hs.2.le _ (hi.mul continuousOn_const).intervalIntegrable
  filter_upwards with x hx
  have hx' : 0 < x := hs.1.trans hx.1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx'.le)]
  exact mul_le_mul_of_nonneg_left (hC (x,s/x)
    ⟨⟨hx'.le, hx.2⟩, div_nonneg hs.1.le hx'.le, (div_le_one hx').mpr hx.1.le⟩)
      (inv_nonneg.mpr hx'.le)

end YoungRuns
