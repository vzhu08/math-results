import AstraLive.GrowthSteps
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace NonnegativeControl
open Polynomial Filter Topology

namespace GrowthFilter

def single (u z : ℂ) (δ : ℝ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (δ : ℂ)⁻¹ • (Complex.exp (δ*z) • taylor (δ : ℂ) -
    Complex.exp (δ*u) • (LinearMap.id : ℂ[X] →ₗ[ℂ] ℂ[X]))

lemma single_apply (u z : ℂ) (δ : ℝ) (P : ℂ[X]) :
    single u z δ P = (δ : ℂ)⁻¹ • (Complex.exp (δ*z) • taylor (δ : ℂ) P -
      Complex.exp (δ*u) • P) := rfl

def lin (z : ℂ) (δ : ℝ) : List ℂ → ℂ[X] →ₗ[ℂ] ℂ[X]
  | [] => LinearMap.id
  | u :: L => (lin z δ L).comp (single u z δ)

lemma single_degree (u z : ℂ) (δ : ℝ) (P : ℂ[X]) :
    (single u z δ P).natDegree ≤ P.natDegree := by
  rw [single_apply]
  exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_smul_le _ _).trans (natDegree_taylor _ _).le) (natDegree_smul_le _ _)))

lemma single_drop (z : ℂ) (δ : ℝ) (P : ℂ[X]) (h : single z z δ P ≠ 0) :
    (single z z δ P).natDegree < P.natDegree := by
  refine lt_of_le_of_ne (single_degree z z δ P) fun he => ?_
  apply leadingCoeff_ne_zero.mpr h
  rw [leadingCoeff, he, single_apply, AddMonoidAlgebra.coeff_smul_apply,
    coeff_sub, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    coeff_taylor_natDegree, leadingCoeff, sub_self, smul_zero]

end GrowthFilter

open GrowthFilter

def filtered (L : List ℂ) (z : ℂ) (δ : ℝ) (P : Polynomial ℂ) : Polynomial ℂ :=
  lin z δ L P

theorem filtered_nil (z : ℂ) (δ : ℝ) (P : Polynomial ℂ) : filtered [] z δ P = P := by
  rw [filtered, lin, LinearMap.id_apply]

theorem filtered_cons (u : ℂ) (L : List ℂ) (z : ℂ) (δ : ℝ) (P : Polynomial ℂ) :
    filtered (u :: L) z δ P = filtered L z δ (single u z δ P) := by
  rw [filtered, lin, LinearMap.comp_apply, filtered]

theorem filtered_degree (L : List ℂ) (z : ℂ) (δ : ℝ) (P : Polynomial ℂ) :
    (filtered L z δ P).natDegree ≤ P.natDegree := by
  induction L generalizing P with
  | nil => rw [filtered_nil]
  | cons u L ih =>
    rw [filtered_cons]
    exact (ih _).trans (single_degree _ _ _ _)

theorem filtered_kill (L : List ℂ) (z : ℂ) (δ : ℝ) (P : Polynomial ℂ)
    (h : P.natDegree < L.count z) : filtered L z δ P = 0 := by
  induction L generalizing P with
  | nil => simp at h
  | cons u L ih =>
    rw [filtered_cons]
    rcases eq_or_ne u z with rfl | hu
    · by_cases hz : single u u δ P = 0
      · rw [hz, filtered, map_zero]
      rw [List.count_cons_self] at h
      exact ih _ ((single_drop u δ P hz).trans_le (Nat.le_of_lt_succ h))
    · rw [List.count_cons_of_ne hu] at h
      exact ih _ ((single_degree _ _ _ _).trans_lt h)

namespace GrowthFilter

lemma steps_mul (L : List ℂ) (a : ℂ) (x : ℕ → ℂ) (j : ℕ) :
    steps L (fun i => a * x i) j = a * steps L x j := by
  induction L generalizing x with
  | nil => rw [steps, steps]
  | cons u L ih =>
    have he : stepSeq u (fun i => a*x i) = fun i => a*stepSeq u x i := by
      funext i
      simp only [stepSeq]
      ring
    rw [steps, he, ih, steps]

def sample (z : ℂ) (δ s : ℝ) (P : ℂ[X]) (i : ℕ) :=
  Complex.exp (z * ((s + (i:ℝ)*δ : ℝ) : ℂ)) * P.eval ((s + (i:ℝ)*δ : ℝ) : ℂ)

lemma step_sample (u z : ℂ) {δ : ℝ} (hd : 0 < δ) (s : ℝ) (P : ℂ[X]) :
    stepSeq (Complex.exp (δ*u)) (sample z δ s P) =
      fun i => (δ : ℂ) * sample z δ s (single u z δ P) i := by
  funext i
  have hn := Complex.ofReal_ne_zero.mpr hd.ne'
  have ht : s + ((↑(i+1) : ℝ))*δ = s + (i:ℝ)*δ + δ := by push_cast; ring
  simp only [stepSeq, sample, ht, Complex.ofReal_add, single_apply, Polynomial.eval_smul,
    smul_eq_mul, eval_sub, taylor_eval]
  rw [mul_add z (↑s + _), Complex.exp_add, mul_comm z (δ : ℂ)]
  field_simp

end GrowthFilter

theorem filtered_eval (L : List ℂ) (z : ℂ) {δ : ℝ} (hd : 0 < δ) (P : Polynomial ℂ)
    (s : ℝ) (j : ℕ) :
    steps (L.map fun a => Complex.exp (δ*a)) (fun i =>
      Complex.exp (z * ((s + (i:ℝ)*δ : ℝ) : ℂ)) * P.eval ((s + (i:ℝ)*δ : ℝ) : ℂ)) j =
    (δ:ℂ)^L.length * Complex.exp (z * ((s + (j:ℝ)*δ : ℝ) : ℂ)) *
      (filtered L z δ P).eval ((s + (j:ℝ)*δ : ℝ) : ℂ) := by
  change steps _ (sample z δ s P) j = _
  induction L generalizing P with
  | nil => simp [sample, steps, filtered_nil]
  | cons u L ih =>
    rw [List.map_cons, steps, step_sample u z hd, steps_mul, ih, filtered_cons,
      List.length_cons, pow_succ]
    ring

namespace GrowthFilter

private lemma commutes (L : List ℂ) (z : ℂ) (δ : ℝ) (x : ℂ) (P : ℂ[X]) :
    taylor x (filtered L z δ P) = filtered L z δ (taylor x P) := by
  induction L generalizing P with
  | nil => rw [filtered_nil, filtered_nil]
  | cons u L ih =>
    rw [filtered_cons, ih, filtered_cons, single_apply, single_apply, map_smul, map_sub,
      map_smul, map_smul, taylor_taylor, taylor_taylor, add_comm x]

def kernel (L : List ℂ) (z : ℂ) (j : ℕ) (δ : ℝ) : ℂ :=
  (filtered L z δ (X^j)).eval 0

private lemma series_zero (L : List ℂ) (z : ℂ) (δ : ℝ) (P : ℂ[X])
    (n : ℕ) (hp : P.natDegree ≤ n) :
    (filtered L z δ P).eval 0 =
    ∑ j ∈ Finset.range (n+1), kernel L z j δ * P.coeff j := by
  have he := P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)
  conv_lhs => rw [he, filtered, map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C_mul', map_smul, Polynomial.eval_smul, smul_eq_mul, mul_comm]
  rfl

private lemma series (L : List ℂ) (z : ℂ) (δ : ℝ) (P : ℂ[X])
    (n : ℕ) (hp : P.natDegree ≤ n) (x : ℂ) :
    (filtered L z δ P).eval x =
    ∑ j ∈ Finset.range (n+1), kernel L z j δ * (taylor x P).coeff j := by
  have hx := series_zero L z δ (taylor x P) n ((natDegree_taylor _ _).le.trans hp)
  rw [← commutes, taylor_eval, zero_add] at hx
  exact hx

private lemma lim_ofReal :
    Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    exact Complex.ofReal_ne_zero.mpr (show 0 < δ from hδ).ne'

/-- Each coefficient is a difference quotient of a function vanishing at the origin. -/
private lemma single_limit (u z : ℂ) (P : ℂ[X]) (k : ℕ) :
    ∃ w : ℂ, Tendsto (fun δ => (single u z δ P).coeff k) (𝓝[>] 0) (𝓝 w) := by
  let F := fun t : ℂ => Complex.exp (t*z) * (taylor t P).coeff k -
    Complex.exp (t*u) * P.coeff k
  have h0 : F 0 = 0 := by simp [F]
  have hd : DifferentiableAt ℂ F 0 := by
    simp only [F, taylor_coeff]
    exact (((differentiableAt_id.mul_const z).cexp).mul ((hasseDeriv k P).differentiableAt)).sub
      ((differentiableAt_id.mul_const u).cexp.mul_const _)
  refine ⟨_, (hd.hasDerivAt.tendsto_slope_zero.comp lim_ofReal).congr'
    (Eventually.of_forall fun δ => ?_)⟩
  dsimp only [Function.comp_apply]
  rw [zero_add, h0, sub_zero, single_apply,
    AddMonoidAlgebra.coeff_smul_apply, coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_smul_apply]
  rfl

private lemma kernel_limit (L : List ℂ) (z : ℂ) (j : ℕ) :
    ∃ w : ℂ, Tendsto (kernel L z j) (𝓝[>] 0) (𝓝 w) := by
  induction L generalizing j with
  | nil =>
    change ∃ w : ℂ, Tendsto (fun δ => (filtered [] z δ (X^j)).eval 0) _ (𝓝 w)
    simp only [filtered_nil]
    exact ⟨_, tendsto_const_nhds⟩
  | cons u L ih =>
    choose α hα using ih
    choose β hβ using single_limit u z (X^j)
    have hlim := tendsto_finsetSum (Finset.range (j+1)) (fun k _ => (hα k).mul (hβ k))
    refine ⟨_, hlim.congr' (Eventually.of_forall fun δ => ?_)⟩
    unfold kernel
    rw [filtered_cons]
    exact (series_zero L z δ _ j ((single_degree u z δ (X^j)).trans
      (natDegree_X_pow _).le)).symm


private lemma exp_difference (z u : ℂ) :
    Tendsto (fun δ : ℝ => (δ:ℂ)⁻¹ * (Complex.exp (δ*z) - Complex.exp (δ*u)))
      (𝓝[>] 0) (𝓝 (z-u)) := by
  have hd (a : ℂ) : HasDerivAt (fun t : ℂ => Complex.exp (t*a)) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const a).cexp
  simpa [Function.comp_def, smul_eq_mul] using
    ((hd z).sub (hd u)).tendsto_slope_zero.comp lim_ofReal

private lemma constant_limit (L : List ℂ) (z : ℂ) :
    Tendsto (kernel L z 0) (𝓝[>] 0) (𝓝 ((L.map fun u => z-u).prod)) := by
  induction L with
  | nil =>
    have h : kernel [] z 0 = fun _ => 1 := by
      funext δ
      simp [kernel, filtered_nil]
    rw [h, List.map_nil, List.prod_nil]
    exact tendsto_const_nhds
  | cons u L ih =>
    rw [List.map_cons, List.prod_cons]
    refine ((exp_difference z u).mul ih).congr' (Eventually.of_forall fun δ => ?_)
    unfold kernel
    rw [filtered_cons]
    simp only [pow_zero, single_apply, taylor_one, C_1, filtered,
      map_smul, map_sub, Polynomial.eval_smul, eval_sub, smul_eq_mul]
    ring

end GrowthFilter

theorem filtered_coeff (L : List ℂ) (z : ℂ) (n : ℕ) :
    ∃ c : ℕ → ℝ → ℂ, (∀ j ≤ n, ∃ w : ℂ, Tendsto (c j) (𝓝[>] 0) (𝓝 w)) ∧
      Tendsto (c 0) (𝓝[>] 0) (𝓝 ((L.map fun u => z-u).prod)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ P : Polynomial ℂ, P.natDegree ≤ n → ∀ x : ℝ,
        (filtered L z δ P).eval (x:ℂ) = ∑ j ∈ Finset.range (n+1),
          c j δ * (Polynomial.taylor (x:ℂ) P).coeff j := by
  exact ⟨kernel L z, fun j _ => kernel_limit L z j, constant_limit L z,
    fun δ _ P hp x => series L z δ P n hp x⟩

end NonnegativeControl
