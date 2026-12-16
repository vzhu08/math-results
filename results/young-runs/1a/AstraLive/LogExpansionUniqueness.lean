import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace YoungRuns

open Filter Set Polynomial
open scoped Topology BigOperators

/-- An expansion from the positive real side through each integral order.
At that order the error is little-o of the corresponding power of `x`. -/
def HasLogExpansion (f : ℝ → ℂ) (P : ℕ → Polynomial ℂ) : Prop :=
  ∀ N : ℕ, Tendsto (fun x : ℝ =>
    (f x - ∑ i ∈ Finset.range (N + 1), (x : ℂ) ^ i * (P i).eval (Real.log x : ℂ)) /
      (x : ℂ) ^ N) (𝓝[>] (0 : ℝ)) (𝓝 0)

private theorem pow_mul_inv_pow {z : ℂ} (hz : z ≠ 0) {i d : ℕ} (hid : i ≤ d) :
    z ^ i * z⁻¹ ^ d = z⁻¹ ^ (d - i) := by
  rw [inv_pow z d, ← pow_mul_pow_sub z hid, mul_inv_rev]
  calc
    _ = (z ^ i * (z ^ i)⁻¹) * (z ^ (d - i))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul, ← inv_pow]

private theorem eval_log_tendsto_zero {p : Polynomial ℂ}
    (h : Tendsto (fun x : ℝ => p.eval (Real.log x : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    p = 0 := by
  classical
  by_contra hp
  let l := 𝓝[>] (0 : ℝ)
  let d := p.natDegree
  have hInv : Tendsto (fun x : ℝ => (Real.log x : ℂ)⁻¹) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
        (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have hsmall : Tendsto (fun x : ℝ => p.eval (Real.log x : ℂ) * (Real.log x : ℂ)⁻¹ ^ d)
      l (𝓝 0) := by simpa only [zero_mul] using h.mul (hInv.pow d)
  have hlead : p.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hds : d ∈ p.support := mem_support_iff.mpr hlead
  have hpowers := tendsto_finsetSum p.support fun k _ =>
    (tendsto_const_nhds (x := p.coeff k)).mul (hInv.pow (d - k))
  have hlimit : (∑ k ∈ p.support, p.coeff k * (0 : ℂ) ^ (d - k)) = p.coeff d := by
    rw [Finset.sum_eq_single d]
    · rw [Nat.sub_self, pow_zero, mul_one]
    · intro k hk hne
      have hkd := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
      rw [zero_pow (by change k ≤ d at hkd; omega), mul_zero]
    · exact fun h => (h hds).elim
  rw [hlimit] at hpowers
  have heq :
      (fun x : ℝ => ∑ k ∈ p.support, p.coeff k * (Real.log x : ℂ)⁻¹ ^ (d - k))
        =ᶠ[l] fun x => p.eval (Real.log x : ℂ) * (Real.log x : ℂ)⁻¹ ^ d := by
    have hneg := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (0 : ℝ))
    filter_upwards [hneg] with x hx
    have hx' : (Real.log x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
    rw [eval_eq_sum, Polynomial.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_assoc, pow_mul_inv_pow hx' (le_natDegree_of_ne_zero (mem_support_iff.mp hk))]
  exact hlead (tendsto_nhds_unique (hpowers.congr' heq) hsmall)

/-- The log polynomial at each order of a one-sided expansion is unique.
This does not require any bound on logarithmic degrees across orders. -/
theorem log_expansion_unique {f : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ}
    (hP : HasLogExpansion f P) (hQ : HasLogExpansion f Q) : P = Q := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    apply sub_eq_zero.mp
    apply eval_log_tendsto_zero
    have hh := (hQ n).sub (hP n)
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have he : (∑ i ∈ Finset.range n, (x : ℂ) ^ i * (Q i).eval (Real.log x : ℂ)) =
        ∑ i ∈ Finset.range n, (x : ℂ) ^ i * (P i).eval (Real.log x : ℂ) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
    simp only [Finset.sum_range_succ, he, eval_sub]
    field_simp [hx']
    ring

end YoungRuns
