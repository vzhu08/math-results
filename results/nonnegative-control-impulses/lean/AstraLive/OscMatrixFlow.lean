import AstraLive.OscBase
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace NonnegativeControl.OscMatrix
open scoped Matrix.Norms.Operator
open Matrix NormedSpace

variable {n : ℕ}
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def actL {R : Type} [RCLike R] (x : Fin n → R) :
    Sq n R →L[R] (Fin n → R) :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun M => M.mulVec x
    map_add' := fun M N => Matrix.add_mulVec M N x
    map_smul' := fun c M => Matrix.smul_mulVec c M x
  } : Sq n R →ₗ[R] (Fin n → R))

theorem flow_exp (A : Sq n ℝ) (s : ℝ) : eflow A s = exp (s • A) := by
  ext i j
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)).mapL
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)
  change (∑' k : ℕ, (s ^ k * (A ^ k) i j) / (Nat.factorial k : ℝ)) =
    ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap) (exp (s • A))
  refine Eq.trans ?_ h.tsum_eq
  refine tsum_congr fun k => ?_
  change _ = (((k.factorial : ℝ)⁻¹ • (s • A)^k) i j)
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem flow_analytic (A : Sq n ℝ) (x : Fin n → ℝ) :
    AnalyticOnNhd ℝ (fun s => (eflow A s).mulVec x) Set.univ := by
  intro s _
  simp_rw [flow_exp]
  have ha : AnalyticAt ℝ (fun t : ℝ => t • A) s :=
    analyticAt_id.fun_smul analyticAt_const
  exact ((actL x).analyticAt _).comp ((exp_analytic _).comp ha)

theorem flow_deriv (A : Sq n ℝ) (x : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (fun t => (eflow A t).mulVec x) ((eflow A s).mulVec (A.mulVec x)) s := by
  simp_rw [flow_exp, Matrix.mulVec_mulVec]
  exact (actL x).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const A s)

theorem flow_separate [Nonempty (Fin n)] (A : Sq n ℝ) (B : Fin n → ℝ)
    (hB : LinearIndependent ℝ (fun j : Fin n => (A ^ j.val).mulVec B))
    (p : (Fin n → ℝ) →L[ℝ] ℝ) (hp : ∀ s, p ((eflow A s).mulVec B) = 0) : p = 0 := by
  have vanish (j : ℕ) : ∀ s, p ((eflow A s).mulVec ((A^j).mulVec B)) = 0 := by
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      intro s
      have h := p.hasFDerivAt.comp_hasDerivAt s (flow_deriv A ((A^j).mulVec B) s)
      have f : p ∘ (fun t => (eflow A t).mulVec ((A^j).mulVec B)) = fun _ => 0 := funext ih
      rw [f] at h
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact h.unique (hasDerivAt_const s 0)
  have top := hB.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi])
  have hs : Submodule.span ℝ (Set.range (fun j : Fin n => (A ^ j.val).mulVec B)) ≤
      LinearMap.ker p.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h := vanish j.val 0
    rw [flow_exp, zero_smul, exp_zero, Matrix.one_mulVec] at h
    exact h
  rw [top] at hs
  apply ContinuousLinearMap.ext
  intro x
  exact hs Submodule.mem_top

def liftM (A : Sq n ℝ) : Sq n ℂ := Complex.ofRealHom.mapMatrix A

def liftV (x : Fin n → ℝ) : Fin n → ℂ := Complex.ofRealHom ∘ x

def liftP (p : (Fin n → ℝ) →L[ℝ] ℝ) : (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i * (p (Pi.single i 1) : ℂ)
  map_add' v w := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
    Finset.mul_sum]

theorem liftP_real (p : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) :
    liftP p (liftV x) = (p x : ℂ) := by
  have he : ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hf := congrArg p he
  rw [map_sum] at hf
  simp only [map_smul, smul_eq_mul] at hf
  rw [← hf, Complex.ofReal_sum]
  simp only [liftP, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul]
  rfl

theorem liftM_exp (A : Sq n ℝ) (s : ℝ) :
    liftM (eflow A s) = exp ((s : ℂ) • liftM A) := by
  have hc : Continuous (Complex.ofRealHom.mapMatrix : Sq n ℝ → Sq n ℂ) := by
    apply continuous_matrix
    intro i j
    change Continuous fun M : Sq n ℝ => ((M i j : ℝ) : ℂ)
    exact Complex.continuous_ofReal.comp ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous)
  rw [flow_exp, liftM]
  refine Eq.trans (map_exp _ hc (s • A)) ?_
  congr 1
  ext i j
  change ((s * A i j : ℝ) : ℂ) = (s : ℂ) * (A i j : ℂ)
  exact Complex.ofReal_mul _ _

theorem lift_sequence (A : Sq n ℝ) (p : (Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n → ℝ) (δ : ℝ) (j : ℕ) :
    (p ((eflow A ((j : ℝ)*δ)).mulVec x) : ℂ) =
      liftP p ((exp ((δ : ℂ) • liftM A)^j).mulVec (liftV x)) := by
  have hm : liftM (eflow A ((j : ℝ)*δ)) = exp ((δ : ℂ) • liftM A)^j := by
    rw [liftM_exp, Complex.ofReal_mul, Complex.ofReal_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
    exact exp_nsmul j ((δ : ℂ) • liftM A)
  rw [← liftP_real, ← hm]
  congr 1
  funext i
  exact Complex.ofRealHom.map_mulVec _ _ i

end NonnegativeControl.OscMatrix
