import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open FourierTransform MeasureTheory Filter
open scoped FourierTransform ContDiff

noncomputable section
namespace AsymmetricFourier.Packet

abbrev S := SchwartzMap ℝ ℂ

/-- A compact frequency bump normalized to unit integral. -/
lemma bump :
    ∃ g : S, (∫ x, g x) = 1 ∧ g 0 ≠ 0 ∧ ∀ x : ℝ, 1 ≤ |x| → g x = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let d := ∫ x, f x
  have hd : 0 < d := by
    have hi := f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport
    apply (integral_pos_iff_support_of_nonneg f.nonneg' hi).mpr
    rw [f.support_eq]
    exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr f.rOut_pos)
  let g := fun x => ((f x / d : ℝ) : ℂ)
  have hg : HasCompactSupport g :=
    f.hasCompactSupport.comp_left (g := fun u : ℝ => ((u / d : ℝ) : ℂ)) (by simp)
  have hgc : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (f.contDiff.div_const d)
  refine ⟨hg.toSchwartzMap hgc, ?_, ?_, ?_⟩
  · change (∫ x, ((f x / d : ℝ) : ℂ)) = 1
    rw [integral_complex_ofReal, integral_div, div_self hd.ne', Complex.ofReal_one]
  · change ((f 0 / d : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr
      (div_pos (f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)) hd).ne'
  · intro x hx
    have hz : f x = 0 := by
      apply f.zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs]
      exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) hx
    change ((f x / d : ℝ) : ℂ) = 0
    simp [hz]

lemma inverse_zero (g : S) (hg : (∫ x, g x) = 1) : (𝓕⁻ g) 0 = 1 := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simpa using hg

def frequency (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * t

def phase (t x : ℝ) : ℂ := Complex.exp (frequency t * x)

@[simp] lemma phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase, frequency, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

lemma frequency_norm (t : ℝ) : ‖frequency t‖ = 2 * Real.pi * |t| := by
  simp [frequency, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

def wave (ψ : S) (a t w x : ℝ) : ℂ := phase t x * (w * ψ (w * (x - a)))

lemma smooth (ψ : S) (a t w : ℝ) (k : ℕ∞) : ContDiff ℝ k (wave ψ a t w) := by
  have hc : ContDiff ℝ k (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul hc).cexp.mul
    (contDiff_const.mul ((ψ.smooth k).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma wave_deriv (ψ : S) (a t w : ℝ) :
    deriv (wave ψ a t w) =
    fun x => frequency t * wave ψ a t w x + w * wave (SchwartzMap.derivCLM ℂ ℂ ψ) a t w x := by
  funext x
  have hφ : HasDerivAt (phase t) (phase t x * frequency t) x := by
    simpa only [Complex.ofReal_one, mul_one] using!
      ((hasDerivAt_id' x).ofReal_comp.const_mul (frequency t)).cexp
  have harg : HasDerivAt (fun y : ℝ => w * (y - a)) w x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul w
  have hψ := (ψ.hasDerivAt (w * (x - a))).scomp x harg
  have hd := (hφ.mul (hψ.const_mul (w : ℂ))).deriv
  change deriv (phase t * (fun y => (w : ℂ) * ψ (w * (y - a)))) x = _
  refine hd.trans ?_
  simp only [wave, Complex.real_smul, Function.comp_apply, SchwartzMap.derivCLM_apply]
  ring

lemma wave_deriv_succ (ψ : S) (a t w : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv (k+1) (wave ψ a t w) x =
      frequency t * iteratedDeriv k (wave ψ a t w) x +
        w * iteratedDeriv k (wave (SchwartzMap.derivCLM ℂ ℂ ψ) a t w) x := by
  rw [iteratedDeriv_succ', wave_deriv]
  have h1 : ContDiff ℝ k (fun y => frequency t * wave ψ a t w y) :=
    contDiff_const.mul (smooth ψ a t w k)
  have h2 : ContDiff ℝ k
      (fun y => (w : ℂ) * wave (SchwartzMap.derivCLM ℂ ℂ ψ) a t w y) :=
    contDiff_const.mul (smooth _ a t w k)
  rw [iteratedDeriv_fun_add h1.contDiffAt h2.contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field]

lemma decay0 (ψ : S) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, (1 + |y|)^N * ‖ψ y‖ ≤ C := by
  let B := 2 ^ N * (Finset.Iic (N,0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) ψ
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), fun y => ?_⟩
  apply le_trans _ (le_max_right _ B)
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N,0))
    (k := N) (n := 0) le_rfl le_rfl ψ y
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h

-- Differentiating either costs the frequency or replaces the envelope
-- by its derivative and gains the factor w.
lemma weighted (ψ : S) (N k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ,
      (1 + w * |x - a|) ^ N * ‖iteratedDeriv k (wave ψ a t w) x‖ ≤ C * (1 + |t|)^k := by
  induction k generalizing ψ with
  | zero =>
    obtain ⟨C, hC, hc⟩ := decay0 ψ N
    refine ⟨C, hC, fun a t w hw hw' x => ?_⟩
    rw [iteratedDeriv_zero, pow_zero, mul_one]
    have h := hc (w * (x - a))
    rw [abs_mul, abs_of_pos hw] at h
    unfold wave
    rw [norm_mul, phase_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hw') (by positivity)) h
  | succ k ih =>
    obtain ⟨C, hC, hc⟩ := ih ψ
    obtain ⟨E, hE, he⟩ := ih (SchwartzMap.derivCLM ℂ ℂ ψ)
    refine ⟨2 * Real.pi * C + E, by positivity, fun a t w hw hw' x => ?_⟩
    let d := (1 + w * |x - a|) ^ N
    have hd : 0 ≤ d := by unfold d; positivity
    let u := iteratedDeriv k (wave ψ a t w) x
    let v := iteratedDeriv k (wave (SchwartzMap.derivCLM ℂ ℂ ψ) a t w) x
    have hu : d * ‖u‖ ≤ C * (1 + |t|)^k := hc a t w hw hw' x
    have hv : d * ‖v‖ ≤ E * (1 + |t|)^k := he a t w hw hw' x
    have ht : |t| ≤ 1 + |t| := by linarith
    have hwt : w ≤ 1 + |t| := by linarith [abs_nonneg t]
    rw [wave_deriv_succ]
    calc
      _ ≤ d * (‖frequency t * u‖ + ‖(w : ℂ) * v‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hd
      _ = (2 * Real.pi * |t|) * (d * ‖u‖) + w * (d * ‖v‖) := by
        rw [norm_mul, norm_mul, frequency_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
        ring
      _ ≤ (2 * Real.pi * (1 + |t|)) * (C * (1 + |t|)^k) +
          (1 + |t|) * (E * (1 + |t|)^k) := by
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hu (by positivity) (by positivity))
          (mul_le_mul hwt hv (by positivity) (by positivity))
      _ = _ := by ring

lemma distance (a t w x : ℝ) (hw : 0 < w) :
    |x| ≤ (1 + |a| + |t| + w⁻¹) * (1 + w * |x - a|) := by
  let R := 1 + |a| + |t| + w⁻¹
  have ha : |a| ≤ R := by unfold R; linarith [abs_nonneg t, inv_pos.mpr hw]
  have hr : w⁻¹ ≤ R := by unfold R; linarith [abs_nonneg a, abs_nonneg t]
  calc
    |x| ≤ |a| + |x - a| := by simpa only [add_sub_cancel] using abs_add_le a (x - a)
    _ = |a| + w⁻¹ * (w * |x - a|) := by rw [inv_mul_cancel_left₀ hw.ne']
    _ ≤ R + R * (w * |x - a|) := add_le_add ha (mul_le_mul_of_nonneg_right hr (by positivity))
    _ = _ := by change R + _ = R * _; ring

lemma control (ψ : S) (p k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ,
      |x| ^ p * ‖iteratedDeriv k (wave ψ a t w) x‖ ≤
      C * (1 + |a| + |t| + w⁻¹) ^ (p + k) := by
  obtain ⟨C, hC, hc⟩ := weighted ψ p k
  refine ⟨C, hC, fun a t w hw hw' x => ?_⟩
  let R := 1 + |a| + |t| + w⁻¹
  have hr : 0 ≤ R := by unfold R; positivity
  have ht : 1 + |t| ≤ R := by unfold R; linarith [abs_nonneg a, inv_pos.mpr hw]
  calc
    _ ≤ (R * (1 + w * |x - a|)) ^ p * ‖iteratedDeriv k (wave ψ a t w) x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (distance a t w x hw) p)
        (norm_nonneg _)
    _ ≤ R ^ p * (C * (1 + |t|)^k) := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc a t w hw hw' x) (pow_nonneg hr _)
    _ ≤ R ^ p * (C * R^k) := by gcongr
    _ = _ := by change _ = C * R ^ (p + k); ring

lemma fourier_kernel (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ y, phase (-x) y * f y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [smul_eq_mul]
  unfold phase frequency
  congr 2
  push_cast
  ring

lemma phase_shift (a t w x y : ℝ) (hw : 0 < w) :
    phase (-x) y * phase t y =
      phase (t - x) a * phase (-((x - t) / w)) (w * (y - a)) := by
  unfold phase frequency
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  have hw' := Complex.ofReal_ne_zero.mpr hw.ne'
  field_simp
  ring

lemma scaled_integral (a w : ℝ) (hw : 0 < w) (f : ℝ → ℂ) :
    (∫ y, (w : ℂ) * f (w * (y - a))) = ∫ y, f y := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => f (w * y)) a,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hw),
    Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hw.ne')]

lemma fourier_wave (ψ : S) (a t w x : ℝ) (hw : 0 < w) :
    𝓕 (wave ψ a t w) x = phase (t - x) a * (𝓕 ψ) ((x - t) / w) := by
  rw [fourier_kernel, SchwartzMap.fourier_coe, fourier_kernel]
  let f := fun y : ℝ => phase (-((x - t) / w)) y * ψ y
  calc
    _ = ∫ y : ℝ, phase (t - x) a * ((w : ℂ) * f (w * (y - a))) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only [f, wave]
      rw [← mul_assoc, phase_shift a t w x y hw]
      ring
    _ = _ := by rw [integral_const_mul, scaled_integral a w hw]

-- The requested estimates concern precisely the range 0 < w ≤ 1.
def packet (ψ : S) (a t w : ℝ) : S :=
  if h : 0 < w ∧ w ≤ 1 then
    { toFun := wave ψ a t w
      smooth' := smooth ψ a t w ⊤
      decay' := by
        intro p k
        obtain ⟨C, _, hc⟩ := control ψ p k
        refine ⟨C * (1 + |a| + |t| + w⁻¹) ^ (p + k), fun x => ?_⟩
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact hc a t w h.1 h.2 x }
  else 0

lemma packet_eq (ψ : S) (a t w : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    (packet ψ a t w : ℝ → ℂ) = wave ψ a t w := by
  simp only [packet, hw, hw', and_self, ↓reduceDIte]
  rfl

lemma fourier_packet (g : S) (a t w x : ℝ) (hw : 0 < w) (hw' : w ≤ 1) :
    𝓕 (packet (𝓕⁻ g) a t w) x = phase (t - x) a * g ((x - t) / w) := by
  rw [SchwartzMap.fourier_coe, packet_eq _ a t w hw hw', fourier_wave _ a t w x hw,
    fourier_fourierInv_eq]

end AsymmetricFourier.Packet

open AsymmetricFourier.Packet in
theorem AsymmetricFourier.Wave :
    ∃ ψ : ℝ → ℂ, ψ 0 = 1 ∧
    ∃ A : ℂ, A ≠ 0 ∧
    ∃ W : ℝ → ℝ → ℝ → SchwartzMap ℝ ℂ,
    (∀ a t x : ℝ, W a t 1 x =
      Complex.exp ((2 : ℂ) * Real.pi * Complex.I * t * x) * ψ (x - a)) ∧
    (∀ t w : ℝ, 0 < w → w ≤ 1 → 𝓕 (W 0 t w) t = A) ∧
    (∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ, w ≤ |x - t| → 𝓕 (W a t w) x = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ a t x : ℝ, ‖𝓕 (W a t 1) x‖ ≤ C) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a t w : ℝ, 0 < w → w ≤ 1 →
      ∀ x : ℝ, (1 + w * |x - a|) ^ N * ‖W a t w x‖ ≤ C) ∧
    (∀ p k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a t w : ℝ, 0 < w → w ≤ 1 →
      SchwartzMap.seminorm ℂ p k (W a t w) ≤ C * (1 + |a| + |t| + w⁻¹) ^ q) := by
  obtain ⟨g, hg, h0, hsupport⟩ := bump
  let ψ : S := 𝓕⁻ g
  refine ⟨ψ, inverse_zero g hg, g 0, h0, packet ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a t x
    rw [packet_eq ψ a t 1 zero_lt_one le_rfl]
    simp only [wave, phase, frequency, Complex.ofReal_one, one_mul]
  · intro t w hw hw'
    rw [fourier_packet g 0 t w t hw hw']
    simp [phase]
  · intro a t w hw hw' x hx
    rw [fourier_packet g a t w x hw hw', hsupport, mul_zero]
    rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
    exact hx
  · refine ⟨max 1 (SchwartzMap.seminorm ℂ 0 0 g), zero_lt_one.trans_le (le_max_left _ _),
      fun a t x => ?_⟩
    rw [fourier_packet g a t 1 x zero_lt_one le_rfl, norm_mul, phase_norm, one_mul]
    exact (SchwartzMap.norm_le_seminorm ℂ g _).trans (le_max_right _ _)
  · intro N
    obtain ⟨C, hC, hc⟩ := weighted ψ N 0
    refine ⟨C, hC, fun a t w hw hw' x => ?_⟩
    rw [packet_eq ψ a t w hw hw']
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hc a t w hw hw' x
  · intro p k
    obtain ⟨C, hC, hc⟩ := control ψ p k
    refine ⟨C, hC, p + k, fun a t w hw hw' => ?_⟩
    apply SchwartzMap.seminorm_le_bound' ℂ p k _ (by positivity)
    rw [packet_eq ψ a t w hw hw']
    exact hc a t w hw hw'
