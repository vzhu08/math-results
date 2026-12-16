import AstraLive.FallingAction
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace YoungRuns

open Polynomial Set Filter
open scoped Topology ContDiff

def IntervalODE (f : ℝ → ℂ) (c : ℝ) : Prop :=
  ∃ (r : ℕ) (a : ℕ → Polynomial ℂ), (∃ k ≤ r, a k ≠ 0) ∧
    ∀ t ∈ Ioo (0 : ℝ) c, ∑ k ∈ Finset.range (r+1), (a k).eval (t : ℂ) * (deriv^[k] f) t = 0

variable {f : ℝ → ℂ} {c : ℝ}

theorem interval_ode_of_euler (s : Finset ℕ) (e : ℕ → ℕ) (q : ℕ → Polynomial ℂ)
    (hi : Set.InjOn e s) (hq : ∃ i ∈ s, q i ≠ 0)
    (hf : ∀ t ∈ Ioo (0 : ℝ) c, ContDiffAt ℝ ∞ f t)
    (eq : ∀ t ∈ Ioo (0 : ℝ) c, ∑ i ∈ s, (t : ℂ) ^ e i * actEuler (q i) f t = 0) :
    IntervalODE f c := by
  let r := s.sup (fun i => (q i).natDegree)
  have hb (i : ℕ) : ∃ b : ℕ → ℂ,
      i ∈ s → q i = ∑ k ∈ Finset.range (r+1), C (b k) * fallingEuler ℂ k := by
    by_cases h : i ∈ s
    · obtain ⟨b, h'⟩ := falling_basis r (q i) (Finset.le_sup (f := fun j => (q j).natDegree) h)
      exact ⟨b, fun _ => h'⟩
    exact ⟨0, fun hi => (h hi).elim⟩
  choose b hb using hb
  let a := fun k => (∑ i ∈ s, C (b i k) * X ^ e i) * X ^ k
  refine ⟨r, a, ?_, fun t ht => ?_⟩
  · obtain ⟨i, his, hiq⟩ := hq
    by_contra! hz
    apply hiq
    rw [hb i his]
    apply Finset.sum_eq_zero
    intro k hk
    have h := (mul_eq_zero.mp (hz k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))).resolve_right
      (pow_ne_zero k X_ne_zero)
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff (e i)) h
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single_of_mem i his, ite_eq_left rfl] at hc
    · rw [hc, map_zero, zero_mul]
    · exact fun j hj hji => ite_eq_right (fun he => hji (hi hj his he.symm))
  · have hs : ∀ᶠ y in 𝓝 t, ContDiffAt ℝ ∞ f y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
      exact hf y hy
    rw [← eq t ht]
    simp only [a, eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hb i hi, actEuler_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [actEuler_falling hs]
    ring

def reflectAt (c : ℝ) (f : ℝ → ℂ) (x : ℝ) := f (c - x)

theorem reflect_iterated_deriv (hf : ∀ t ∈ Ioo (0 : ℝ) c, ContDiffAt ℝ ∞ f t)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) c) (k : ℕ) :
    (deriv^[k] (reflectAt c f)) x = (-1 : ℂ) ^ k * (deriv^[k] f) (c-x) := by
  induction k generalizing x with
  | zero => simp [reflectAt]
  | succ k ih =>
    have he : deriv^[k] (reflectAt c f) =ᶠ[𝓝 x]
        fun y => (-1 : ℂ)^k * (deriv^[k] f) (c-y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ih hy
    have hd : ContDiffAt ℝ ∞ (deriv^[k] f) (c-x) := by
      clear ih he
      induction k with
      | zero => exact hf _ ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.derivWithin (by simp)
    have dh : HasDerivAt (fun y => c-y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub c
    have dt := ((hd.differentiableAt (by simp)).hasDerivAt.scomp x dh).const_mul ((-1 : ℂ)^k)
    simp only [Function.comp_def, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one] at dt
    rw [Function.iterate_succ_apply', he.deriv_eq, dt.deriv, Function.iterate_succ_apply',
      pow_succ, mul_assoc]

theorem reflect_smooth (hf : ∀ t ∈ Ioo (0 : ℝ) c, ContDiffAt ℝ ∞ f t)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) c) : ContDiffAt ℝ ∞ (reflectAt c f) x :=
  (hf _ ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩).comp x (contDiffAt_const.sub contDiffAt_id)

private theorem collect_powers (r : ℕ) (b : ℕ → Polynomial ℂ)
    (eq : ∀ᶠ (x : ℝ) in 𝓝[>] (0 : ℝ), ∑ k ∈ Finset.range (r+1),
      (b k).eval (x : ℂ) * actEuler (fallingEuler ℂ k) f x = 0) :
    LocalEulerEquation (fun i => ∑ k ∈ Finset.range (r+1),
      C ((b k).coeff i) * fallingEuler ℂ k) f := by
  let d := (Finset.range (r+1)).sup (fun k => (b k).natDegree)
  have hd (k) (hk : k ∈ Finset.range (r+1)) : (b k).natDegree ≤ d :=
    Finset.le_sup (f := fun j => (b j).natDegree) hk
  refine ⟨d, ?_, ?_⟩
  · intro i hi
    exact Finset.sum_eq_zero fun k hk => by
      rw [coeff_eq_zero_of_natDegree_lt ((hd k hk).trans_lt hi), map_zero, zero_mul]
  filter_upwards [eq] with x hx
  rw [← hx]
  simp only [actEuler_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd k hk)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The reflected operator is finite in both the local coordinate and its
Euler derivative. It retains a nonzero polynomial at some finite shift. -/
theorem IntervalODE.local_euler (eq : IntervalODE f c) (hc : 0 < c)
    (hf : ∀ t ∈ Ioo (0 : ℝ) c, ContDiffAt ℝ ∞ f t) :
    ∃ P, (∃ i, P i ≠ 0) ∧ LocalEulerEquation P (reflectAt c f) := by
  obtain ⟨r, a, ha, he⟩ := eq
  obtain ⟨m, _, hm⟩ := local_euler_indicial (c : ℂ) r a ha
  refine ⟨_, ⟨m, hm⟩, collect_powers r (localCoefficient (c : ℂ) r a) ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hc] with x hx
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (reflectAt c f) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact reflect_smooth hf hy
  have ht := he (c-x) ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  rw [← mul_zero ((x : ℂ)^r), ← ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [localCoefficient, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub,
    Complex.ofReal_sub, actEuler_falling hs, reflect_iterated_deriv hf hx]
  have hsign : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by rw [← mul_pow]; simp
  have hpow : (x : ℂ)^(r-k) * (x : ℂ)^k = (x : ℂ)^r := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  linear_combination (x : ℂ)^(r-k) * (x : ℂ)^k * (a k).eval ((c : ℂ)-x) *
    (deriv^[k] f) (c-x) * hsign + (a k).eval ((c : ℂ)-x) * (deriv^[k] f) (c-x) * hpow

end YoungRuns
