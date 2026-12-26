import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

open Polynomial intervalIntegral Set Filter Topology
open MeasureTheory (volume)
noncomputable section
namespace SLDGEntropy

lemma polyCont (P : ℝ[X]) : Continuous (fun x => P.eval x) :=
  continuous_iff_continuousAt.2 fun x => (P.hasDerivAt x).continuousAt

lemma polyInt (P : ℝ[X]) (i : ℕ) :
    IntervalIntegrable (fun x => x ^ i * P.eval x) volume 0 1 :=
  ((continuous_id.pow i).mul (polyCont P)).intervalIntegrable ..

lemma pair_sum {p : ℕ} (P : ℝ[X]) (hP : P.natDegree ≤ p)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, P.eval x * f x) =
      ∑ i ∈ Finset.range (p+1), P.coeff i * ∫ x in (0:ℝ)..1, x^i * f x := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i hi
    exact (continuous_const.mul ((continuous_id.pow i).mul hf)).intervalIntegrable ..

lemma deg_le {p : ℕ} {P : ℝ[X]} (h : P ∈ degreeLT ℝ (p+1)) : P.natDegree ≤ p := by
  rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at h

lemma unique_mom {p : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p)
    (h : ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * P.eval x) = 0) : P = 0 := by
  have he : (∫ x in (0:ℝ)..1, P.eval x * P.eval x) = 0 := by
    rw [pair_sum P hP _ (polyCont P)]
    exact Finset.sum_eq_zero fun i hi => by rw [h i (by simpa using hi), mul_zero]
  apply P.eq_zero_of_infinite_isRoot
  refine (Icc_infinite (show (0:ℝ) < 1 by norm_num)).mono ?_
  intro y hy
  change P.eval y = 0
  by_contra hne
  have hh := intervalIntegral.integral_pos (show (0:ℝ) < 1 by norm_num)
    ((polyCont P).mul (polyCont P)).continuousOn (fun x _ => mul_self_nonneg _)
    ⟨y, hy, mul_self_pos.mpr hne⟩
  exact hh.ne' he

/-- The moment map is an isomorphism, by testing its kernel against itself. -/
def momentsMap (p : ℕ) : degreeLT ℝ (p+1) →ₗ[ℝ] (Fin (p+1) → ℝ) where
  toFun P i := ∫ x in (0:ℝ)..1, x ^ (i:ℕ) * P.val.eval x
  map_add' P Q := by
    ext i
    simp only [Submodule.coe_add, eval_add, mul_add, Pi.add_apply]
    exact integral_add (polyInt P.val i) (polyInt Q.val i)
  map_smul' c P := by
    ext i
    simp only [Submodule.coe_smul_of_tower, eval_smul, smul_eq_mul, Pi.smul_apply,
      RingHom.id_apply]
    simp_rw [mul_left_comm _ c, integral_const_mul]

lemma moments_surj (p : ℕ) : Function.Surjective (momentsMap p) := by
  let L := (momentsMap p).comp (degreeLTEquiv ℝ (p+1)).symm.toLinearMap
  have hi : Function.Injective (momentsMap p) := by
    intro a b hab
    apply sub_eq_zero.mp
    have h := map_sub (momentsMap p) a b
    rw [hab, sub_self] at h
    apply Subtype.ext
    apply unique_mom (deg_le (a-b).property)
    intro i hi
    exact congrFun h (⟨i, by omega⟩ : Fin (p+1))
  have hs : Function.Surjective L :=
    LinearMap.surjective_of_injective (hi.comp (degreeLTEquiv ℝ (p+1)).symm.injective)
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨(degreeLTEquiv ℝ (p+1)).symm v, hv⟩


lemma exists_basis (p : ℕ) : ∃ B : Fin (p+1) → ℝ[X],
    (∀ i, (B i).natDegree ≤ p) ∧
    (∀ (i k : Fin (p+1)), (∫ x in (0:ℝ)..1, x ^ (k:ℕ) * (B i).eval x) =
      if (k : Fin (p+1)) = i then 1 else 0) := by
  choose b hb using fun i : Fin (p+1) => moments_surj p (fun k => if k = i then 1 else 0)
  exact ⟨fun i => (b i).val, fun i => deg_le (b i).property,
    fun i k => congrFun (hb i) k⟩

/-- A polynomial primitive, with the integration constant fixed at zero. -/
lemma primitive {p : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    ∃ B : ℝ[X], B.natDegree ≤ p+1 ∧ B.eval 0 = 0 ∧
      ∀ x, HasDerivAt (fun z => B.eval z) (P.eval x) x := by
  let B := ∑ i ∈ Finset.range (p+1), C (P.coeff i / (i+1 : ℝ)) * X^(i+1)
  refine ⟨B, natDegree_sum_le_of_forall_le _ _ ?_, ?_, ?_⟩
  · intro i hi
    apply le_trans (natDegree_C_mul_le ..)
    rw [natDegree_X_pow]
    simpa using hi
  · simp [B, eval_finsetSum]
  · intro x
    simp only [B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    apply HasDerivAt.fun_sum
    intro i _
    convert (hasDerivAt_pow (i+1) x).const_mul (P.coeff i / (i+1 : ℝ)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp

lemma eval_by_pair {p : ℕ} (K : ℝ[X])
    (hK : ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * K.eval x) = (0:ℝ)^i)
    {P : ℝ[X]} (hP : P.natDegree ≤ p) :
    (∫ x in (0:ℝ)..1, P.eval x * K.eval x) = P.eval 0 := by
  rw [pair_sum P hP _ (polyCont K), eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  exact Finset.sum_congr rfl fun i hi => congrArg (P.coeff i * ·) (hK i (by simpa using hi))

lemma intOn {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    IntervalIntegrable u volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

lemma endpoint_primitive {p : ℕ} {K : ℝ[X]} (hd : K.natDegree ≤ p)
    (hK : ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * K.eval x) = (0:ℝ)^i) :
    ∃ A : ℝ[X], A.natDegree ≤ p+1 ∧ A.eval 0 = 1 ∧ A.eval 1 = 0 ∧
      (∀ R : ℝ[X], R.natDegree < p → (∫ x in (0:ℝ)..1, A.eval x * R.eval x) = 0) ∧
      (∫ x in (0:ℝ)..1, A.eval x / (1+x)) = ∫ x in (0:ℝ)..1, K.eval x * Real.log (1+x) := by
  obtain ⟨B, hB, hb, hder⟩ := primitive hd
  have htot := hK 0 (Nat.zero_le _)
  simp only [pow_zero, one_mul] at htot
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hder x) ((polyCont K).intervalIntegrable 0 1),
    hb, sub_zero] at htot
  let A : ℝ[X] := 1 - B
  have ha : A.eval 0 = 1 := by simp [A, hb]
  have hb1 : A.eval 1 = 0 := by simp [A, htot]
  have ha' (x : ℝ) : HasDerivAt (fun z => A.eval z) (-K.eval x) x := by
    simpa [A] using (hder x).const_sub 1
  refine ⟨A, (natDegree_sub_le ..).trans (max_le (by simp) hB), ha, hb1, ?_, ?_⟩
  · intro R hr
    obtain ⟨T, ht, ht0, htd⟩ := primitive (le_refl R.natDegree)
    rw [integral_mul_deriv_eq_deriv_mul (fun x _ => ha' x) (fun x _ => htd x)
      ((polyCont K).neg.intervalIntegrable ..) ((polyCont R).intervalIntegrable ..)]
    simp_rw [neg_mul, integral_neg, mul_comm (K.eval _) _, eval_by_pair K hK (ht.trans hr)]
    simp [ht0, hb1]
  · have hlog (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun z => Real.log (1+z)) (1/(1+x)) x := by
      rw [uIcc_of_le zero_le_one] at hx
      exact ((hasDerivAt_id' x).const_add 1).log (by dsimp; linarith [hx.1])
    have hi : ContinuousOn (fun x : ℝ => 1/(1+x)) (Icc 0 1) :=
      continuousOn_const.div (continuous_const.add continuous_id).continuousOn
        (by intro x hx; change 1 + x ≠ 0; linarith [hx.1])
    have h := integral_mul_deriv_eq_deriv_mul (fun x _ => ha' x) hlog
      ((polyCont K).neg.intervalIntegrable ..) (intOn hi)
    simpa only [← mul_div_assoc, mul_one, hb1, zero_mul, add_zero, Real.log_one, mul_zero,
      sub_zero, neg_mul, integral_neg, zero_sub, neg_neg] using h

/-- Dividing Q by X-y and using orthogonality determines the sign of the
Stieltjes integral for every negative y. -/
lemma quotient_pos {p : ℕ} (hp : 1 ≤ p) {A Q : ℝ[X]} (hq : Q.natDegree ≤ p)
    (hAQ : ∀ x, A.eval x = (1-x) * Q.eval x) (hQ0 : Q.eval 0 = 1)
    (ho : ∀ R : ℝ[X], R.natDegree < p → (∫ x in (0:ℝ)..1, A.eval x * R.eval x) = 0)
    (y : ℝ) (hy : y < 0) :
    0 < Q.eval y * ∫ x in (0:ℝ)..1, A.eval x / (x-y) := by
  let R := Q /ₘ (X - C y)
  have hr : R.natDegree < p := by
    dsimp only [R]
    rw [natDegree_divByMonic Q (monic_X_sub_C y), natDegree_X_sub_C]
    omega
  have hd (x : ℝ) : Q.eval y + (x-y) * R.eval x = Q.eval x := by
    have h := modByMonic_add_div Q (X - C y)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    simpa only [R, eval_add, eval_C, eval_mul, eval_sub, eval_X] using congrArg (eval x) h
  have hne : ∀ x ∈ Icc (0:ℝ) 1, x-y ≠ 0 := by intro x hx; linarith [hx.1]
  have hf : ContinuousOn (fun x => A.eval x / (x-y)) (Icc (0:ℝ) 1) :=
    (polyCont A).continuousOn.div (continuous_id.sub continuous_const).continuousOn hne
  have hi : IntervalIntegrable (fun x => Q.eval y * (A.eval x / (x-y))) volume 0 1 :=
    intOn (continuousOn_const.mul hf)
  have hj : IntervalIntegrable (fun x => A.eval x * R.eval x) volume 0 1 :=
    ((polyCont A).mul (polyCont R)).intervalIntegrable ..
  have hsum := integral_add hi hj
  rw [ho R hr, add_zero, integral_const_mul] at hsum
  rw [← hsum]
  have he : ∀ x ∈ Icc (0:ℝ) 1, Q.eval y * (A.eval x / (x-y)) + A.eval x * R.eval x =
      (1-x) * Q.eval x ^ 2 / (x-y) := by
    intro x hx
    rw [hAQ]
    have hx' := hne x hx
    field_simp
    linear_combination (1-x)*Q.eval x * hd x
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact (continuousOn_const.mul hf).add ((polyCont A).mul (polyCont R)).continuousOn
  · intro x hx
    rw [he x ⟨hx.1.le,hx.2⟩]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _)) (by linarith [hx.1])
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    rw [he 0 (left_mem_Icc.mpr zero_le_one), hQ0]
    exact div_pos (by norm_num) (by linarith)

/-- The endpoint evaluation kernel has a strictly positive logarithmic moment. -/
lemma endpoint_pos {p : ℕ} (hp : 1 ≤ p) {K : ℝ[X]} (hd : K.natDegree ≤ p)
    (hK : ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * K.eval x) = (0:ℝ)^i) :
    0 < ∫ x in (0:ℝ)..1, K.eval x * Real.log (1+x) := by
  obtain ⟨A, hA, ha, hb, ho, hl⟩ := endpoint_primitive hd hK
  let Q := -(A /ₘ (X - C 1))
  have hq : Q.natDegree ≤ p := by
    dsimp only [Q]
    rw [natDegree_neg, natDegree_divByMonic A (monic_X_sub_C 1), natDegree_X_sub_C]
    omega
  have hAQ (x : ℝ) : A.eval x = (1-x) * Q.eval x := by
    have h := (mul_divByMonic_eq_iff_isRoot (p:=A) (a:=1)).mpr hb
    have e := congrArg (eval x) h
    rw [eval_mul, eval_sub, eval_X, eval_C] at e
    rw [show Q.eval x = -(A /ₘ (X-C 1)).eval x from eval_neg ..]
    linear_combination -e
  have hQ0 : Q.eval 0 = 1 := by simpa [ha] using (hAQ 0).symm
  have qpos := quotient_pos hp hq hAQ hQ0 ho
  have hq1 : 0 < Q.eval (-1) := by
    by_contra! hh
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num)
      (polyCont Q).continuousOn (show 0 ∈ Icc (Q.eval (-1)) (Q.eval 0) from
        ⟨hh, by rw [hQ0]; norm_num⟩)
    change Q.eval y = 0 at he
    rcases hy.2.eq_or_lt with rfl|hy'
    · exact one_ne_zero (hQ0.symm.trans he)
    · have hw := qpos y hy'
      rw [he, zero_mul] at hw
      exact lt_irrefl _ hw
  have hw := pos_of_mul_pos_right (qpos (-1) (by norm_num)) hq1.le
  rw [← hl]
  simpa only [sub_neg_eq_add, add_comm _ (1:ℝ)] using hw

end SLDGEntropy
end
