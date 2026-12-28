import AstraLive.Moments
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Topology
noncomputable section
open scoped RealInnerProductSpace Polynomial

namespace HeatBoundary

private abbrev sineMeasure := (volume : Measure ℝ).restrict (Ioo 0 1)

private def sineMode (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((n : ℝ) * Real.pi) * x)

private def cosineArg (x : ℝ) : ℝ := Real.cos (Real.pi * x)

private lemma sine_mul_int {f : ℝ → ℝ} (hf : Integrable f sineMeasure)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun x => f x * g x) sineMeasure :=
  IntegrableOn.mul_continuousOn_of_subset (K := Icc 0 1)
    hf hg.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self

private lemma sine_integral_constant (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (∫ x, c * sineMode n x ∂sineMeasure) / ((n : ℝ) * Real.pi) =
      (1 + (-1 : ℝ) ^ (n + 1)) * c / (((n : ℝ) * Real.pi) ^ 2) := by
  have hr : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
  have hi : ((n : ℝ) * Real.pi) * (∫ x, sineMode n x ∂sineMeasure) =
      1 - (-1 : ℝ) ^ n := by
    unfold sineMeasure sineMode
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one, integral_sin, Real.cos_zero,
      Real.cos_nat_mul_pi]
  rw [integral_const_mul, pow_succ (-1 : ℝ), mul_neg_one, ← sub_eq_add_neg, ← hi]
  field_simp

private lemma cosine_shift (n : ℕ) (x : ℝ) :
    2 * sineMode (n + 1) x * cosineArg x = sineMode (n + 2) x + sineMode n x := by
  unfold sineMode cosineArg
  rw [show ((↑(n+2) : ℝ) * Real.pi) * x =
        ((↑(n+1) : ℝ) * Real.pi) * x + Real.pi * x by push_cast; ring,
      show (n : ℝ) * Real.pi * x =
        ((↑(n+1) : ℝ) * Real.pi) * x - Real.pi * x by push_cast; ring,
      Real.sin_add, Real.sin_sub]
  ring

-- Multiplication by cos(πx) shifts sine modes up and down one index.
private lemma sine_polynomial {f : ℝ → ℝ} (hf : Integrable f sineMeasure)
    (h : ∀ n, (∫ x, f x * sineMode n x ∂sineMeasure) = 0)
    (p : ℝ[X]) (n : ℕ) :
    (∫ x, f x * sineMode n x * p.eval (cosineArg x) ∂sineMeasure) = 0 := by
  have hi (m : ℕ) (q : ℝ[X]) :
      Integrable (fun x => f x * sineMode m x * q.eval (cosineArg x)) sineMeasure := by
    refine sine_mul_int (sine_mul_int hf ?_) ?_
    · unfold sineMode
      fun_prop
    · exact q.continuous.comp (by unfold cosineArg; fun_prop)
  induction p using Polynomial.induction_on generalizing n with
  | C a =>
      simp only [Polynomial.eval_C, integral_mul_const, h n, zero_mul]
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (hi n p) (hi n q), ihp n, ihq n, add_zero]
  | monomial k a ih =>
      cases n with
      | zero => simp [sineMode]
      | succ n =>
        let q := Polynomial.C a * Polynomial.X ^ k
        have eq (x : ℝ) :
            f x * sineMode (n+1) x *
                (Polynomial.C a * Polynomial.X ^ (k+1)).eval (cosineArg x) =
              (f x * sineMode (n+2) x * q.eval (cosineArg x) +
                f x * sineMode n x * q.eval (cosineArg x)) / 2 := by
          rw [← add_mul, ← mul_add, ← cosine_shift]
          simp only [q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
          ring
        simp_rw [eq]
        rw [integral_div, integral_add (hi (n+2) q) (hi n q), ih (n+2), ih n]
        norm_num

-- Approximate g on the interval by polynomials evaluated at cos(πx).
private lemma cosine_test {w : ℝ → ℝ} (hw : Integrable w sineMeasure)
    (hp : ∀ p : ℝ[X], (∫ x, w x * p.eval (cosineArg x) ∂sineMeasure) = 0)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, w x * g x ∂sineMeasure) = 0 := by
  let G := fun t : ℝ => g (Real.arccos t / Real.pi)
  have hG : Continuous G :=
    hg.comp (Real.continuous_arccos.div_const Real.pi)
  have hGx (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : G (cosineArg x) = g x := by
    have h0 := mul_nonneg Real.pi_pos.le hx.1.le
    have h1 : Real.pi * x ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le hx.2.le
    simp only [G, cosineArg, Real.arccos_cos h0 h1, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hε (ε : ℝ) (hε : 0 < ε) :
      ‖∫ x, w x * g x ∂sineMeasure‖ ≤ (∫ x, ‖w x‖ ∂sineMeasure) * ε := by
    obtain ⟨p, hnear⟩ := exists_polynomial_near_of_continuousOn (-1) 1 G hG.continuousOn ε hε
    have hpg : Continuous (fun x => p.eval (cosineArg x)) := by
      exact p.continuous.comp (by unfold cosineArg; fun_prop)
    rw [← sub_zero (∫ x, w x * g x ∂sineMeasure), ← hp p,
      ← integral_sub (sine_mul_int hw hg) (sine_mul_int hw hpg), ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.norm.mul_const ε) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    have ha := hnear (cosineArg x) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    rw [hGx x hx, abs_sub_comm] at ha
    rw [← mul_sub, norm_mul, Real.norm_eq_abs (g x - _)]
    exact mul_le_mul_of_nonneg_left ha.le (norm_nonneg _)
  apply norm_le_zero_iff.mp
  have ht : Tendsto (fun ε : ℝ => (∫ x, ‖w x‖ ∂sineMeasure) * ε) (𝓝[>] 0)
      (𝓝 ((∫ x, ‖w x‖ ∂sineMeasure) * 0)) :=
    tendsto_const_nhds.mul nhdsWithin_le_nhds
  rw [mul_zero] at ht
  exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin hε)

-- The residual times sin(πx) is orthogonal to a dense subspace of L².
private lemma sine_dense {w : ℝ → ℝ} (hw : MemLp w 2 sineMeasure)
    (h : ∀ g : ℝ → ℝ, Continuous g → (∫ x, w x * g x ∂sineMeasure) = 0) :
    ∀ᵐ x ∂sineMeasure, w x = 0 := by
  let W := hw.toLp w
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ sineMeasure ℝ
      (by norm_num : (2 : ENNReal) ≠ ⊤)
  have hz : W = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    refine hd.induction_on (p := fun v => ⟪W, v⟫ = 0) W
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) ?_
    intro g
    rw [L2.inner_def]
    refine Eq.trans ?_ (h g g.continuous)
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 sineMeasure ℝ g]
      with x hx hg
    rw [Real.inner_apply, show W x = w x from hx, hg]
  exact (hw.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hz))

theorem sine_complete (c : ℝ) (y : ℝ → ℝ)
    (hy : MeasureTheory.MemLp y 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (h : ∀ n : ℕ, 0 < n →
      (∫ x in Set.Ioo (0 : ℝ) 1, y x * Real.sin (((n : ℝ) * Real.pi) * x)) /
        ((n : ℝ) * Real.pi) =
        (1 + (-1 : ℝ) ^ (n+1)) * c / (((n : ℝ) * Real.pi) ^ 2)) :
    Filter.Eventually (fun x => y x = c)
      (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let f : ℝ → ℝ := fun x => y x - c
  have hf : MemLp f 2 sineMeasure := hy.sub (memLp_const c)
  have hfi := hf.integrable (by norm_num)
  have hmode (n : ℕ) : (∫ x, f x * sineMode n x ∂sineMeasure) = 0 := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [sineMode]
    have hnz : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by positivity) Real.pi_ne_zero
    have hcn : Continuous (sineMode n) := by unfold sineMode; fun_prop
    have heq : (∫ x, y x * sineMode n x ∂sineMeasure) =
        (∫ x, c * sineMode n x ∂sineMeasure) :=
      (div_left_inj₀ hnz).mp ((h n hn).trans (sine_integral_constant c n hn).symm)
    simp only [f, sub_mul]
    rw [integral_sub (sine_mul_int (hy.integrable (by norm_num)) hcn)
      (sine_mul_int (integrable_const c) hcn), heq, sub_self]
  let w := fun x => f x * sineMode 1 x
  have hw : MemLp w 2 sineMeasure := by
    have hs : Continuous (sineMode 1) := by unfold sineMode; fun_prop
    refine hf.mono (hf.aestronglyMeasurable.mul hs.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (sineMode _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  have hz := sine_dense hw (cosine_test (hw.integrable (by norm_num))
    (fun p => sine_polynomial hfi hmode p 1))
  filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxx
  have hs : 0 < sineMode 1 x := by
    simp only [sineMode, Nat.cast_one, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hxx.1)
      (mul_lt_of_lt_one_right Real.pi_pos hxx.2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hs.ne')

end HeatBoundary

namespace HeatBoundary

theorem data {c : ℝ} {y : ℝ → ℝ}
    (hy : MeasureTheory.MemLp y 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hne : ¬ Filter.Eventually (fun x => y x = c)
      (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    let b := fun n : ℕ =>
      (∫ x in Set.Ioo (0 : ℝ) 1, y x * Real.sin (((n : ℝ) * Real.pi) * x)) /
        ((n : ℝ) * Real.pi)
    Tendsto b atTop (𝓝 0) ∧ ∃ n, 0 < n ∧ rhs c b 0 n ≠ 0 := by
  let b := fun n : ℕ =>
    (∫ x in Ioo (0 : ℝ) 1, y x * Real.sin (((n : ℝ) * Real.pi) * x)) /
      ((n : ℝ) * Real.pi)
  change Tendsto b atTop (𝓝 0) ∧ ∃ n, 0 < n ∧ rhs c b 0 n ≠ 0
  constructor
  · have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.pi) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
    let A := ∫ x in Ioo (0 : ℝ) 1, ‖y x‖
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      ((tendsto_const_nhds (x := A)).div_atTop ht)
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le
    rw [show b n = (∫ x, y x * sineMode n x ∂sineMeasure) / ((n : ℝ) * Real.pi) from rfl,
      norm_div, Real.norm_of_nonneg hn]
    refine div_le_div_of_nonneg_right ?_ hn
    refine norm_integral_le_of_norm_le (hy.integrable (by norm_num)).norm ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs (sineMode _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
  · by_contra! hz
    apply hne
    apply sine_complete c y hy
    intro n hn
    have he := hz n hn
    simp only [rhs, φ, mul_zero, Real.exp_zero, mul_one, sub_eq_zero] at he
    exact he.symm

namespace First

lemma zero_forces_data {c : ℝ} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {μ : Bool → Measure ℝ} (hμ : Feasible c b 0 μ) :
    ∀ n, 0 < n → rhs c b 0 n = 0 := by
  let mass := fun i => (μ i).real univ
  have hm (n : ℕ) (i : Bool) : (∫ x, φ n x ∂μ i) = mass i := by
    have : IsFiniteMeasure (μ i) := (hμ.1 i).1
    have h0 : ∀ᵐ x ∂μ i, x ∈ Icc (0 : ℝ) 0 := ae_iff.mpr (hμ.1 i).2
    have hφ : φ n =ᵐ[μ i] (fun _ => (1 : ℝ)) := by
      filter_upwards [h0] with x hx
      rw [le_antisymm hx.2 hx.1]
      simp [φ]
    rw [integral_congr_ae hφ, integral_const, smul_eq_mul, mul_one]
  have he (n : ℕ) (hn : 0 < n) : mass false + sign n * mass true = rhs c b 0 n := by
    rw [← hm n false, ← hm n true]
    exact hμ.2 n hn
  let k := fun j : ℕ => 2 * j + 1
  have ho (j : ℕ) : sign (k j) = 1 := by
    unfold sign k
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]
    norm_num
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (f := id)
    (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
  have hr : Tendsto (fun j => rate (k j)) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      ((tendsto_natCast_atTop_atTop.comp hk).atTop_mul_const Real.pi_pos)
  have hp (j : ℕ) : mass false + mass true = (1 + 1) * c / rate (k j) - b (k j) := by
    simpa only [ho j, rhs, φ, mul_zero, Real.exp_zero, mul_one, one_mul] using
      he (k j) (Nat.succ_pos _)
  have hzero : mass false + mass true = 0 := by
    have ht : Tendsto (fun j => (1 + 1) * c / rate (k j) - b (k j)) atTop (𝓝 (0 - 0)) :=
      (tendsto_const_nhds.div_atTop hr).sub (hb.comp hk)
    simp only [sub_zero, ← hp] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hn (i : Bool) : 0 ≤ mass i := measureReal_nonneg
  have hf : mass false = 0 := by linarith [hn false, hn true]
  have ht : mass true = 0 := by linarith
  intro n hn'
  rw [← he n hn', hf, ht, mul_zero, add_zero]

lemma pair_continuous {q : ℕ → ℝ} (hq : (Function.support q).Finite)
    {a : ℝ → ℕ → ℝ} (ha : ∀ n, Continuous (fun x => a x n)) :
    Continuous (fun x => pair q (a x)) := by
  have he (x : ℝ) : pair q (a x) = ∑ n ∈ hq.toFinset, q n * a x n := by
    refine tsum_eq_sum fun n hn => ?_
    have : q n = 0 := by simpa [Function.mem_support] using hn
    rw [this, zero_mul]
  simp_rw [he]
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (ha n))

lemma poly_pair (q : ℕ → ℝ) (i : Bool) (s : ℝ) : poly q i s =
    pair q (fun n => (if i then sign n else 1) * φ n s) := by
  unfold pair poly
  apply tsum_congr
  intro n
  ring

def bump (q : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ := q n + if n = 1 then ε else 0

lemma bump_finite {q : ℕ → ℝ} (hq : (Function.support q).Finite) (ε : ℝ) :
    (Function.support (bump q ε)).Finite := by
  refine (hq.insert 1).subset ?_
  intro n hn
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr (by simpa [Function.mem_support, bump, h] using hn)

lemma bump_pair {q : ℕ → ℝ} (hq : (Function.support q).Finite)
    (ε : ℝ) (a : ℕ → ℝ) :
    pair (bump q ε) a = pair q a + ε * a 1 := by
  have hqs : Summable (fun n => q n * a n) := by
    refine summable_of_ne_finset_zero (s := hq.toFinset) fun n hn => ?_
    have : q n = 0 := by simpa [Function.mem_support] using hn
    rw [this, zero_mul]
  have hs : Summable (fun n : ℕ => if n = 1 then ε * a n else 0) := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    simp [show n ≠ 1 by simpa using hn]
  unfold pair bump
  simp only [add_mul, ite_mul, zero_mul]
  rw [hqs.tsum_add hs, tsum_ite_eq]

lemma bump_pos {q : ℕ → ℝ} (hq : (Function.support q).Finite)
    {ε : ℝ} (he : 0 < ε) (i : Bool) (s : ℝ) (h : 0 ≤ poly q i s) :
    0 < poly (bump q ε) i s := by
  rw [poly_pair, bump_pair hq]
  rw [poly_pair] at h
  apply add_pos_of_nonneg_of_pos h
  apply mul_pos he
  have ho : sign 1 = 1 := by norm_num [sign]
  simpa only [ho, ite_self, one_mul, φ] using Real.exp_pos (-rate 1 * s)

-- A strict separation persists at nearby times. Perturbing the first
-- mode makes both separating polynomials strictly positive at the endpoint.
lemma dual_closed {c T : ℝ} {b : ℕ → ℝ} (hT : 0 ≤ T)
    (hcl : T ∈ closure {S : ℝ | 0 < S ∧ Dual c b S}) :
    Dual c b T := by
  intro q hq hq0 hpos
  by_contra! hneg
  have hc : Continuous (fun t : ℝ => pair q (rhs c b T) + t * rhs c b T 1) := by
    fun_prop
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0,
      pair q (rhs c b T) + t * rhs c b T 1 < 0 :=
    (hc.continuousAt.eventually_lt continuousAt_const
      (by simpa using hneg)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, he, hε⟩ := ((eventually_mem_nhdsWithin).and hs).exists
  let r := bump q ε
  have hr := bump_finite hq ε
  have hr0 : r 0 = 0 := by simp [r, bump, hq0]
  have hrT : pair r (rhs c b T) < 0 := by rw [bump_pair hq]; exact hε
  have hp (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < poly r i s :=
    bump_pos hq he i s (hpos i s hs)
  have hc' : Continuous (fun s => pair r (rhs c b s)) := by
    apply pair_continuous hr
    intro n
    unfold rhs φ
    fun_prop
  have hneg' : ∀ᶠ s in 𝓝 T, pair r (rhs c b s) < 0 :=
    hc'.continuousAt.eventually_lt continuousAt_const hrT
  have hpos' : ∀ᶠ s in 𝓝 T, ∀ i : Bool, 0 < poly r i s := by
    refine eventually_all.mpr fun i => ?_
    have hc'' : Continuous (fun s => poly r i s) := by
      simp_rw [poly_pair]
      apply pair_continuous hr
      intro n
      unfold φ
      fun_prop
    exact continuousAt_const.eventually_lt hc''.continuousAt (hp i T ⟨hT, le_rfl⟩)
  obtain ⟨l, u, hlu, hlu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpos'
  obtain ⟨S, ⟨hSu, hSneg⟩, _, hSD⟩ :=
    mem_closure_iff_nhds.mp hcl _ ((gt_mem_nhds hlu.2).and hneg')
  apply hSneg.not_ge
  refine hSD r hr hr0 fun i s hs => ?_
  rcases le_or_gt s T with hst | hst
  · exact (hp i s ⟨hs.1, hst⟩).le
  · exact (hlu' ⟨hlu.1.trans hst, hs.2.trans_lt hSu⟩ i).le

end First

theorem dual_inf {c : ℝ} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hne : ∃ n, 0 < n ∧ rhs c b 0 n ≠ 0)
    (hlarge : ∃ S : ℝ, 0 < S ∧ Dual c b S)
    (realize : ∀ S : ℝ, 0 ≤ S → Dual c b S → ∃ μ, Feasible c b S μ) :
    ∃ T : ℝ, 0 < T ∧ Dual c b T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ Dual c b S := by
  let A := {S : ℝ | 0 < S ∧ Dual c b S}
  have hA : A.Nonempty := hlarge
  have hB : 0 ∈ lowerBounds A := fun _ hs => hs.1.le
  have hT : 0 ≤ sInf A := le_csInf hA hB
  have hD : Dual c b (sInf A) :=
    First.dual_closed hT (csInf_mem_closure hA ⟨0, hB⟩)
  have ht : 0 < sInf A := by
    refine lt_of_le_of_ne hT fun heq => ?_
    rw [← heq] at hD
    obtain ⟨μ, hμ⟩ := realize 0 le_rfl hD
    obtain ⟨n, hn, hn'⟩ := hne
    exact hn' (First.zero_forces_data hb hμ n hn)
  refine ⟨sInf A, ht, hD, fun S hS hlt hds => ?_⟩
  exact hlt.not_ge (csInf_le (s := A) ⟨0, hB⟩ ⟨hS, hds⟩)

end HeatBoundary
