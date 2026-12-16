import AstraLive.WeakEulerTransfer
import AstraLive.LocalEulerProof

noncomputable section
namespace YoungRuns

open Polynomial Filter
open scoped Topology ContDiff

/-- Extend a list of values on the monomials linearly. -/
def onPowers (u : ℕ → ℂ) : Polynomial ℂ →ₗ[ℂ] ℂ :=
  lsum fun k => LinearMap.mulRight ℂ (u k)

theorem onPowers_apply (u : ℕ → ℂ) (p : Polynomial ℂ) :
    onPowers u p = ∑ i ∈ p.support, p.coeff i * u i := rfl

theorem onPowers_monomial (u : ℕ → ℂ) (n : ℕ) (c : ℂ) :
    onPowers u (monomial n c) = c * u n := by
  rw [onPowers, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

theorem onPowers_X_mul (u : ℕ → ℂ) (p : Polynomial ℂ) :
    onPowers u (X * p) = onPowers (fun i => u (i+1)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial n c => rw [X_mul_monomial, onPowers_monomial, onPowers_monomial]

theorem actEuler_linear (p : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) :
    actEuler p f x = onPowers (fun k => (realEuler^[k] f) x) p := rfl

theorem actEuler_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (p : ι → Polynomial ℂ)
    (f : ℝ → ℂ) (x : ℝ) :
    actEuler (∑ i ∈ s, C (a i) * p i) f x = ∑ i ∈ s, a i * actEuler (p i) f x := by
  simp only [actEuler_linear, ← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul]

variable {f : ℝ → ℂ} {x : ℝ}

private theorem smooth_iterate (h : ContDiffAt ℝ ∞ f x) (i : ℕ) :
    ContDiffAt ℝ ∞ (realEuler^[i] f) x := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Complex.ofRealCLM.contDiff.contDiffAt.mul (ih.derivWithin (by simp))

theorem actEuler_X_mul (h : ContDiffAt ℝ ∞ f x) (p : Polynomial ℂ) :
    actEuler (X * p) f x = realEuler (actEuler p f) x := by
  rw [actEuler_linear, onPowers_X_mul, onPowers_apply]
  rw [realEuler]
  unfold actEuler
  have hd (i : ℕ) := ((smooth_iterate h i).differentiableAt (by simp)).hasDerivAt.const_mul
    (p.coeff i)
  rw [(HasDerivAt.fun_sum (u := p.support) (fun i _ => hd i)).deriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.iterate_succ_apply', realEuler]
  ring

theorem actEuler_falling (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (k : ℕ) :
    actEuler (fallingEuler ℂ k) f x = (x : ℂ)^k * (deriv^[k] f) x := by
  induction k generalizing x with
  | zero =>
    rw [actEuler_linear, show fallingEuler ℂ 0 = monomial 0 1 by simp [fallingEuler],
      onPowers_monomial]
    simp
  | succ k ih =>
    have he : actEuler (fallingEuler ℂ k) f =ᶠ[𝓝 x]
        (fun y : ℝ => (y : ℂ)^k * (deriv^[k] f) y) := by
      filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
      exact ih hy
    have hh : ContDiffAt ℝ ∞ (deriv^[k] f) x := by
      clear ih he
      induction k with
      | zero => exact hf.self_of_nhds
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.derivWithin (by simp)
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have ht := (hd.fun_pow k).fun_mul (hh.differentiableAt (by simp)).hasDerivAt
    have hp : fallingEuler ℂ (k+1) =
        X * fallingEuler ℂ k - C (k : ℂ) * fallingEuler ℂ k := by
      rw [← sub_mul, mul_comm]
      exact Finset.prod_range_succ _ _
    rw [hp, actEuler_linear, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      ← actEuler_linear, ← actEuler_linear, actEuler_X_mul hf.self_of_nhds, realEuler,
      he.deriv_eq, ht.deriv, ih hf, Function.iterate_succ_apply']
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

/-- Every polynomial of degree at most r expands in the first r+1 monic
falling factorials. No choice of basis coefficients is needed by callers. -/
theorem falling_basis (r : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ r) :
    ∃ a : ℕ → ℂ, p = ∑ k ∈ Finset.range (r+1), C (a k) * fallingEuler ℂ k := by
  induction r generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    simpa [fallingEuler] using eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ r ih =>
    let c := p.coeff (r+1)
    let q := p - C c * fallingEuler ℂ (r+1)
    have hq : q.natDegree ≤ r := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [show q = _ from rfl, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
      · rw [← h, falling_top_coeff, mul_one, show c = _ from rfl, sub_self]
      rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
        coeff_eq_zero_of_natDegree_lt (by rw [falling_degree]; exact h), mul_zero, sub_zero]
    obtain ⟨b, hb⟩ := ih q hq
    refine ⟨fun k => if k = r+1 then c else b k, ?_⟩
    simp only [Finset.sum_range_succ (n := r+1), ↓reduceIte]
    have he : p = q + C c * fallingEuler ℂ (r+1) := (sub_add_cancel _ _).symm
    rw [he, hb]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.mem_range.mp hk).ne]

end YoungRuns
