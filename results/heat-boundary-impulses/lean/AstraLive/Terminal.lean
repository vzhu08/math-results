import AstraLive.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Taub

def L (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ s, Real.exp (-z * s) ∂μ

lemma L_nonneg (μ : Measure ℝ) (z : ℝ) : 0 ≤ L μ z :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma L_mono {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : L μ y ≤ L μ x := by
  have hi : ∀ z : ℝ, 0 ≤ z → Integrable (fun s => Real.exp (-z * s)) μ := by
    intro z hz
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hμ] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hs
  apply integral_mono_ae (hi y (hx.trans hxy)) (hi x hx)
  filter_upwards [hμ] with s hs
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hxy) hs)

/-- A monotone Laplace transform is determined asymptotically by samples with
successive frequency ratio tending to one. -/
lemma extend_samples (u : ℕ → ℝ) (hu : Tendsto u atTop atTop) (hm : Monotone u)
    (hpos : ∀ n, 0 < u n) (hr : Tendsto (fun n => u (n+1) / u n) atTop (𝓝 1))
    (F : ℝ → ℝ) (hp : ∀ z, 0 ≤ F z)
    (hF : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → F y ≤ F x) {c : ℝ}
    (hc : Tendsto (fun n => u n * F (u n)) atTop (𝓝 c)) :
    Tendsto (fun z => z * F z) atTop (𝓝 c) := by
  have hlo : Tendsto (fun n => u n * F (u (n+1))) atTop (𝓝 c) := by
    have h := ((tendsto_add_atTop_iff_nat 1).mpr hc).div hr one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards with n
    dsimp
    have := hpos n
    have := hpos (n+1)
    field_simp
  have hhi : Tendsto (fun n => u (n+1) * F (u n)) atTop (𝓝 c) := by
    have h := hr.mul hc
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with n
    have := hpos n
    field_simp
  have between : ∀ N : ℕ, ∀ x, u N ≤ x →
      ∃ n, N ≤ n ∧ u n ≤ x ∧ x < u (n+1) := by
    intro N x hx
    have he : ∃ n, x < u n := (hu.eventually (eventually_gt_atTop x)).exists
    have hgt := Nat.find_spec he
    have hn : N < Nat.find he := lt_of_not_ge fun h => (not_lt_of_ge ((hm h).trans hx)) hgt
    refine ⟨Nat.find he - 1, by omega, ?_, ?_⟩
    · exact le_of_not_gt (Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he))
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.eventually (lt_mem_nhds ha))
    filter_upwards [eventually_ge_atTop (u N)] with x hx
    obtain ⟨n, hn, hn₁, hn₂⟩ := between N x hx
    exact lt_of_lt_of_le (hN n hn) (mul_le_mul hn₁
      (hF ((hpos n).le.trans hn₁) hn₂.le) (hp _) ((hpos n).le.trans hn₁))
  · intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hhi.eventually (gt_mem_nhds ha))
    filter_upwards [eventually_ge_atTop (u N)] with x hx
    obtain ⟨n, hn, hn₁, hn₂⟩ := between N x hx
    exact lt_of_le_of_lt (mul_le_mul hn₂.le (hF (hpos n).le hn₁)
      (hp _) (hpos _).le) (hN n hn)

def idx (k n : ℕ) := 2 * n + k

lemma idx_top (k : ℕ) : Tendsto (idx k) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => by unfold idx; simp; omega) tendsto_id

lemma rate_top : Tendsto rate atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
  unfold rate
  simpa only [sq] using h.atTop_mul_atTop₀ h

lemma rate_ratio (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => rate (idx k (n+1)) / rate (idx k n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => ((idx k n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (idx_top k)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h)
  have h2 := h1.pow 2
  rw [add_zero, one_pow] at h2
  apply h2.congr'
  filter_upwards with n
  have hpos : 0 < (idx k n : ℝ) := by exact_mod_cast (by unfold idx; omega : 0 < idx k n)
  have hi : (idx k (n+1) : ℝ) = (idx k n : ℝ) + 2 := by
    simp only [idx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  dsimp [rate]
  rw [hi]
  have := Real.pi_pos
  field_simp

lemma rate_extend (k : ℕ) (hk : 0 < k)
    (F : ℝ → ℝ) (hp : ∀ z, 0 ≤ F z)
    (hF : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → F y ≤ F x) {c : ℝ}
    (hc : Tendsto (fun n => rate (idx k n) * F (rate (idx k n))) atTop (𝓝 c)) :
    Tendsto (fun z => z * F z) atTop (𝓝 c) := by
  apply extend_samples (fun n => rate (idx k n)) (rate_top.comp (idx_top k)) _ _
    (rate_ratio k hk) F hp hF hc
  · intro n m hnm
    have hij : idx k n ≤ idx k m := by unfold idx; omega
    dsimp only [rate]
    gcongr
  · intro n
    have h : 0 < idx k n := by unfold idx; omega
    unfold rate
    positivity

lemma sampled_limit {c : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {T : ℝ} (hT : 0 < T)
    {μ : Bool → Measure ℝ} (hf : Feasible c b T μ) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => rate (idx k n) *
      (L (μ false) (rate (idx k n)) + sign k * L (μ true) (rate (idx k n))))
      atTop (𝓝 ((1 + sign k) * c)) := by
  have h := (rate_top.comp (idx_top k)).atTop_mul_const hT
  have hr := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).div_const T
  have hq := (tendsto_const_nhds (x := (1 + sign k) * c)).sub ((hb.comp (idx_top k)).mul hr)
  rw [zero_mul, sub_zero] at hq
  apply hq.congr'
  filter_upwards with n
  have hn : 0 < idx k n := by unfold idx; omega
  have hp : 0 < rate (idx k n) := by unfold rate; positivity
  have hs : sign (idx k n) = sign k := by
    simp [sign, idx, pow_add, pow_mul]
  have eq := hf.2 (idx k n) hn
  rw [hs] at eq
  change L (μ false) (rate (idx k n)) + sign k * L (μ true) (rate (idx k n)) = _ at eq
  simp only [Function.comp_apply, pow_one, eq, φ, neg_mul]
  field_simp

lemma ae_pos {c : ℝ} {b : ℕ → ℝ} {T : ℝ} {μ : Bool → Measure ℝ}
    (hf : Feasible c b T μ) (i : Bool) : ∀ᵐ s ∂μ i, 0 ≤ s := by
  have ha : ∀ᵐ s ∂μ i, s ∈ Icc 0 T := ae_iff.mpr (hf.1 i).2
  exact ha.mono fun _ h => h.1

lemma laplace_limit {c : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {T : ℝ} (hT : 0 < T)
    {μ : Bool → Measure ℝ} (hf : Feasible c b T μ) (i : Bool) :
    Tendsto (fun z => z * L (μ i) z) atTop (𝓝 c) := by
  have : ∀ j, IsFiniteMeasure (μ j) := fun j => (hf.1 j).1
  have hodd : Tendsto (fun z => z * (L (μ false) z + L (μ true) z)) atTop (𝓝 (2*c)) := by
    apply rate_extend 1 (by norm_num) _ (fun z => add_nonneg (L_nonneg _ _) (L_nonneg _ _))
      (fun hx hy => add_le_add (L_mono (ae_pos hf false) hx hy) (L_mono (ae_pos hf true) hx hy))
    simpa [show sign 1 = 1 by norm_num [sign], show (1:ℝ) + 1 = 2 by norm_num]
      using sampled_limit hb hT hf 1 (by norm_num)
  have heven : Tendsto (fun n => rate (idx 2 n) *
      (L (μ false) (rate (idx 2 n)) - L (μ true) (rate (idx 2 n)))) atTop (𝓝 0) := by
    simpa [show sign 2 = -1 by norm_num [sign], sub_eq_add_neg]
      using sampled_limit hb hT hf 2 (by norm_num)
  apply rate_extend 2 (by norm_num) _ (L_nonneg _) (fun hx hy => L_mono (ae_pos hf i) hx hy)
  have hsum := hodd.comp (rate_top.comp (idx_top 2))
  cases i
  · have h := (hsum.add heven).div_const 2
    rw [add_zero, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  · have h := (hsum.sub heven).div_const 2
    rw [sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring

def kernel (z : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-z*s) * f (Real.exp (-z*s))

def A (μ : Measure ℝ) (z : ℝ) (f : ℝ → ℝ) : ℝ :=
  z * ∫ s, kernel z f s ∂μ

def avg (f : ℝ → ℝ) : ℝ := ∫ x in Icc (0:ℝ) 1, f x

lemma kernel_arg {z s : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s) :
    Real.exp (-z*s) ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hs)⟩

lemma kernel_int {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {z : ℝ} (hz : 0 ≤ z) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (kernel z f) μ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x : ℝ => x * f x) (s := Icc (0:ℝ) 1) (by fun_prop)
  exact Integrable.of_bound (by unfold kernel; fun_prop) B
    (hμ.mono fun _ hs => hB _ (kernel_arg hz hs))

lemma kernel_mono {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {z : ℝ} (hz : 0 ≤ z) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) : A μ z f ≤ A μ z g := by
  apply mul_le_mul_of_nonneg_left _ hz
  apply integral_mono_ae (kernel_int hμ hz hf) (kernel_int hμ hz hg)
  filter_upwards [hμ] with s hs
  exact mul_le_mul_of_nonneg_left (h _ (kernel_arg hz hs)) (Real.exp_pos _).le

lemma avg_poly (n : ℕ) (r : ℝ) :
    avg (fun x => r * x ^ n) = r / ((n : ℝ)+1) := by
  unfold avg
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [div_eq_mul_inv]

lemma poly_limit {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {c : ℝ} (hL : Tendsto (fun z => z * L μ z) atTop (𝓝 c)) (p : Polynomial ℝ) :
    Tendsto (fun z => A μ z (fun x => p.eval x)) atTop
      (𝓝 (c * avg (fun x => p.eval x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hpc : Continuous (fun x => p.eval x) := by fun_prop
    have hqc : Continuous (fun x => q.eval x) := by fun_prop
    simp only [Polynomial.eval_add, avg,
      integral_add (hpc.integrableOn_Icc) (hqc.integrableOn_Icc), mul_add]
    apply (hp.add hq).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    unfold A
    rw [← mul_add, ← integral_add (kernel_int hμ hz hpc) (kernel_int hμ hz hqc)]
    simp only [kernel, mul_add]
  | monomial n r =>
    simp only [Polynomial.eval_monomial, avg_poly]
    have hk : 0 < (n : ℝ)+1 := by positivity
    have h := (hL.comp (tendsto_id.const_mul_atTop hk)).mul_const (r / ((n : ℝ)+1))
    apply h.congr'
    filter_upwards with z
    have hfun : kernel z (fun x => r * x ^ n) =
        fun s => r * Real.exp (-(((n : ℝ)+1)*z) * s) := by
      ext s
      simp only [kernel]
      rw [← Real.exp_nat_mul, show -(((n : ℝ)+1)*z) * s = -z*s + n * (-z*s) by ring,
        Real.exp_add]
      ring
    simp only [A, hfun, integral_const_mul, Function.comp_apply, id_eq, L]
    field_simp

lemma avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) : avg f ≤ avg g :=
  setIntegral_mono_on hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc h

lemma lower_poly {c a : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : a < c * avg f) :
    ∃ p : Polynomial ℝ, (∀ x ∈ Icc (0:ℝ) 1, p.eval x ≤ f x) ∧
      a < c * avg (fun x => p.eval x) := by
  let δ := (c * avg f - a) / (4 * c)
  have hd : 0 < δ := div_pos (sub_pos.mpr ha) (by positivity)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hd
  let p := q - Polynomial.C δ
  refine ⟨p, ?_, ?_⟩
  · intro x hx
    simp only [p, Polynomial.eval_sub, Polynomial.eval_C]
    linarith [(abs_lt.mp (hq x hx)).2]
  · have hlo : avg (fun x => f x - 2*δ) ≤ avg (fun x => p.eval x) := by
      apply avg_mono (by fun_prop) (by fun_prop)
      intro x hx
      simp only [p, Polynomial.eval_sub, Polynomial.eval_C]
      linarith [(abs_lt.mp (hq x hx)).1]
    have heq : avg (fun x => f x - 2*δ) = avg f - 2*δ := by
      unfold avg
      rw [integral_sub hf.integrableOn_Icc (integrable_const _), setIntegral_const]
      simp [Real.volume_real_Icc]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hlo hc.le)
    rw [heq]
    have he : 4 * c * δ = c * avg f - a := by unfold δ; field_simp
    linarith

lemma cont_limit {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ s ∂μ, 0 ≤ s)
    {c : ℝ} (hc : 0 < c) (hL : Tendsto (fun z => z * L μ z) atTop (𝓝 c))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun z => A μ z f) atTop (𝓝 (c * avg f)) := by
  have lower : ∀ (g : ℝ → ℝ), Continuous g → ∀ a : ℝ, a < c * avg g →
      ∀ᶠ z in atTop, a < A μ z g := by
    intro g hg a ha
    obtain ⟨p,hp,hpa⟩ := lower_poly hc hg ha
    filter_upwards [(poly_limit hμ hL p).eventually (lt_mem_nhds hpa),
      eventually_ge_atTop (0:ℝ)] with z hz hz'
    exact lt_of_lt_of_le hz (kernel_mono hμ hz' (by fun_prop) hg hp)
  apply tendsto_order.mpr
  refine ⟨lower f hf, ?_⟩
  intro a ha
  have hneg : -a < c * avg (fun x => -f x) := by
    simp only [avg, integral_neg, mul_neg, neg_lt_neg_iff]
    exact ha
  filter_upwards [lower _ hf.neg _ hneg] with z hz
  simpa only [A, kernel, Pi.neg_apply, mul_neg, integral_neg, neg_lt_neg_iff] using hz

/-- Weight undoing the exponential tilt above a chosen threshold. -/
def tail (a : ℝ) : ℝ → ℝ := (Icc a 1).indicator (fun x => x⁻¹)

lemma tail_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (tail a) (Icc (0:ℝ) 1) := by
  have h : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a 1) := by
    apply continuousOn_id.inv₀
    intro x hx
    exact (ha.trans_le hx.1).ne'
  exact ((integrable_indicator_iff measurableSet_Icc).mpr
    h.integrableOn_Icc).integrableOn

lemma tail_avg {t : ℝ} (ht : 0 ≤ t) : avg (tail (Real.exp (-t))) = t := by
  have ha : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hb : Icc (Real.exp (-t)) 1 ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc_left (Real.exp_pos _).le
  unfold avg tail
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hb,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    integral_inv_of_pos (Real.exp_pos _) zero_lt_one, one_div, Real.log_inv, Real.log_exp, neg_neg]

/-- Linear transition between two truncated reciprocal weights. -/
def ramp (a b x : ℝ) : ℝ :=
  min 1 (max 0 ((x - a) / (b - a))) / max a x

lemma ramp_cont {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous (ramp a b) := by
  have num : Continuous (fun x : ℝ => min 1 (max 0 ((x - a) / (b - a)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have den : Continuous (fun x : ℝ => max a x) := continuous_const.max continuous_id
  exact num.div den (fun x => (ha.trans_le (le_max_left _ _)).ne')

lemma ramp_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ramp a b x ≤ tail a x := by
  by_cases hax : a ≤ x
  · have h : x ∈ Icc a 1 := ⟨hax,hx.2⟩
    unfold ramp tail
    rw [indicator_of_mem h, max_eq_right hax, ← one_div]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (ha.le.trans hax)
  · have h : x ∉ Icc a 1 := fun hm => hax hm.1
    have hn : (x - a) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hax)) (sub_nonneg.mpr hab.le)
    unfold ramp tail
    rw [indicator_of_notMem h, max_eq_left hn, min_eq_right zero_le_one, zero_div]

lemma le_ramp {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : ℝ) :
    tail b x ≤ ramp a b x := by
  by_cases h : x ∈ Icc b 1
  · have hx : a ≤ x := hab.le.trans h.1
    have he : 1 ≤ (x - a) / (b - a) :=
      (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right h.1 _)
    unfold ramp tail
    rw [indicator_of_mem h, max_eq_right hx, min_eq_left (he.trans (le_max_right _ _)), one_div]
  · unfold ramp tail
    rw [indicator_of_notMem h]
    exact div_nonneg (le_min zero_le_one (le_max_left _ _)) (ha.le.trans (le_max_left _ _))

lemma avg_ramp {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    u ≤ avg (ramp (Real.exp (-v)) (Real.exp (-u))) ∧
    avg (ramp (Real.exp (-v)) (Real.exp (-u))) ≤ v := by
  have hab := Real.exp_lt_exp.mpr (neg_lt_neg huv)
  have hi := (ramp_cont (Real.exp_pos (-v)) (Real.exp (-u))).integrableOn_Icc
    (a := (0:ℝ)) (b := 1) (μ := volume)
  constructor
  · calc
      u = avg (tail (Real.exp (-u))) := (tail_avg hu).symm
      _ ≤ _ := setIntegral_mono_on (tail_int (Real.exp_pos _)) hi measurableSet_Icc
        (fun x _ => le_ramp (Real.exp_pos _) hab x)
  · calc
      _ ≤ avg (tail (Real.exp (-v))) := setIntegral_mono_on hi
        (tail_int (Real.exp_pos _)) measurableSet_Icc (ramp_le (Real.exp_pos _) hab)
      _ = v := tail_avg (hu.trans huv.le)

lemma kernel_tail {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) :
    kernel h⁻¹ (tail (Real.exp (-1))) s =
      (Icc (0:ℝ) h).indicator (fun _ => (1:ℝ)) s := by
  have hiff : Real.exp (-(h⁻¹) * s) ∈ Icc (Real.exp (-1)) 1 ↔ s ∈ Icc 0 h := by
    have hup := (kernel_arg (inv_pos.mpr hh).le hs).2
    rw [mem_Icc, and_iff_left hup, Real.exp_le_exp, neg_mul, neg_le_neg_iff,
      inv_mul_le_iff₀ hh, mul_one, mem_Icc, and_iff_right hs]
  unfold kernel tail
  by_cases hm : s ∈ Icc 0 h
  · rw [indicator_of_mem hm, indicator_of_mem (hiff.mpr hm),
        mul_inv_cancel₀ (Real.exp_pos _).ne']
  · rw [indicator_of_notMem hm, indicator_of_notMem (mt hiff.mp hm), mul_zero]

lemma terminal_from_laplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ s ∂μ, 0 ≤ s) {c : ℝ} (hc : 0 < c)
    (hL : Tendsto (fun z => z * L μ z) atTop (𝓝 c)) :
    Tendsto (fun h : ℝ => (μ (Icc 0 h)).toReal / h) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have ih : ∀ h : ℝ, Integrable ((Icc 0 h).indicator (fun _ => (1:ℝ))) μ :=
    fun _ => (integrable_const _).indicator measurableSet_Icc
  have mass : ∀ h : ℝ, (μ (Icc 0 h)).toReal / h =
      h⁻¹ * ∫ s, (Icc 0 h).indicator (fun _ => (1:ℝ)) s ∂μ := by
    intro h
    rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one, div_eq_inv_mul]
    rfl
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u, hu, hu1⟩ := exists_between
      (max_lt zero_lt_one ((div_lt_one hc).mpr ha))
    have hu0 : 0 < u := (le_max_left _ _).trans_lt hu
    have hau : a < c*u := (div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt hu)
    let f := ramp (Real.exp (-1)) (Real.exp (-u))
    have hf : Continuous f := ramp_cont (Real.exp_pos _) _
    have hfa : a < c * avg f := hau.trans_le
      (mul_le_mul_of_nonneg_left (avg_ramp hu0.le hu1).1 hc.le)
    have hlim := (cont_limit hμ hc hL hf).comp tendsto_inv_nhdsGT_zero
    filter_upwards [hlim.eventually (lt_mem_nhds hfa), self_mem_nhdsWithin] with h hr hh
    change 0 < h at hh
    apply lt_of_lt_of_le hr
    rw [mass]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
    apply integral_mono_ae (kernel_int hμ (inv_pos.mpr hh).le hf) (ih _)
    filter_upwards [hμ] with s hs
    change kernel h⁻¹ f s ≤ _
    rw [← kernel_tail hh hs]
    exact mul_le_mul_of_nonneg_left
      (ramp_le (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_lt_neg hu1)) _
        (kernel_arg (inv_pos.mpr hh).le hs)) (Real.exp_pos _).le
  · intro a ha
    obtain ⟨v, hv, hva⟩ := exists_between ((one_lt_div hc).mpr ha)
    have hvc : c*v < a := (lt_div_iff₀' hc).mp hva
    let f := ramp (Real.exp (-v)) (Real.exp (-1))
    have hf : Continuous f := ramp_cont (Real.exp_pos _) _
    have hfa : c * avg f < a := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (avg_ramp zero_le_one hv).2 hc.le) hvc
    have hlim := (cont_limit hμ hc hL hf).comp tendsto_inv_nhdsGT_zero
    filter_upwards [hlim.eventually (gt_mem_nhds hfa), self_mem_nhdsWithin] with h hr hh
    change 0 < h at hh
    apply lt_of_le_of_lt _ hr
    rw [mass]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
    apply integral_mono_ae (ih _) (kernel_int hμ (inv_pos.mpr hh).le hf)
    filter_upwards [hμ] with s hs
    change _ ≤ kernel h⁻¹ f s
    rw [← kernel_tail hh hs]
    exact mul_le_mul_of_nonneg_left
      (le_ramp (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_lt_neg hv)) _) (Real.exp_pos _).le
end Taub

theorem terminal_law {c : ℝ} (hc : 0 < c) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) {T : ℝ} (hT : 0 < T)
    {μ : Bool → Measure ℝ} (hf : Feasible c b T μ) (i : Bool) :
    Tendsto (fun h : ℝ => (μ i (Icc 0 h)).toReal / h) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have : IsFiniteMeasure (μ i) := (hf.1 i).1
  exact Taub.terminal_from_laplace (Taub.ae_pos hf i) hc (Taub.laplace_limit hb hT hf i)
end HeatBoundary
