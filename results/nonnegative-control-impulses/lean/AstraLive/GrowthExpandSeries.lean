import AstraLive.GrowthBase

noncomputable section
namespace NonnegativeControl.GrowthExpansion
open scoped Matrix.Norms.Operator
open Matrix NormedSpace Polynomial OscMatrix

variable {n : ℕ}

def poly (D : Sq n ℂ) (p : (Fin n → ℂ) →ₗ[ℂ] ℂ) (v : Fin n → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range n, C ((i.factorial : ℂ)⁻¹ * p ((D^i).mulVec v)) * X^i

lemma degree (hn : 0 < n) (D : Sq n ℂ) (p : (Fin n → ℂ) →ₗ[ℂ] ℂ) (v : Fin n → ℂ) :
    (poly D p v).natDegree < n := by
  have h : (poly D p v).natDegree ≤ n-1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_X_pow_le _ i).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
  omega

lemma exp_nil (D : Sq n ℂ) (v : Fin n → ℂ) (h : (D^n).mulVec v = 0) (t : ℂ) :
    (exp (t • D)).mulVec v =
      ∑ i ∈ Finset.range n, (i.factorial : ℂ)⁻¹ • t^i • (D^i).mulVec v := by
  have hs : HasSum (fun i : ℕ => (i.factorial : ℂ)⁻¹ • t^i • (D^i).mulVec v)
      ((exp (t • D)).mulVec v) := by
    refine ((exp_series_hasSum_exp' (𝕂 := ℂ) (t • D)).mapL (actL v)).congr_fun ?_
    intro i
    change _ = ((i.factorial : ℂ)⁻¹ • (t • D)^i).mulVec v
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec]
  apply hs.unique
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have hn : n ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
  have hzero : (D^i).mulVec v = 0 := by
    rw [← Nat.sub_add_cancel hn, pow_add, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [hzero, smul_zero, smul_zero]

lemma scalar_split (M : Sq n ℂ) (v : Fin n → ℂ) (z t : ℂ) :
    (exp (t • M)).mulVec v =
      Complex.exp (z*t) • (exp (t • (M - z • (1 : Sq n ℂ)))).mulVec v := by
  let D := M - z • (1 : Sq n ℂ)
  have hsum : t • M = (z*t) • (1 : Sq n ℂ) + t • D := by
    rw [show D = M - z • (1 : Sq n ℂ) from rfl, smul_sub, smul_smul, mul_comm z t,
      add_sub_cancel]
  have hc := (Commute.one_left (t • D)).smul_left (z*t)
  have he : exp (t • M) = exp ((z*t) • (1 : Sq n ℂ)) * exp (t • D) := by
    rw [hsum]
    exact exp_add_of_commute hc
  rw [he, ← Matrix.mulVec_mulVec]
  exact exp_eigen (by rw [Matrix.smul_mulVec, Matrix.one_mulVec])

lemma exp_poly (M : Sq n ℂ) (p : (Fin n → ℂ) →ₗ[ℂ] ℂ) (v : Fin n → ℂ) (z : ℂ)
    (h : ((M - z • (1 : Sq n ℂ))^n).mulVec v = 0) (t : ℂ) :
    p ((exp (t • M)).mulVec v) =
      Complex.exp (z*t) * (poly (M - z • 1) p v).eval t := by
  rw [scalar_split M v z t, exp_nil _ _ h, map_smul, smul_eq_mul, map_sum, poly,
    Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

end NonnegativeControl.GrowthExpansion
