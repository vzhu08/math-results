import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import AstraLive.LabelModel

open scoped BigOperators

namespace OrbitLabels

private theorem cube_exp_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℝ) :
    (∑ x : I → Bool, Real.exp (∑ i : I, a i * s (x i))) ≤
      (Fintype.card (I → Bool) : ℝ) * Real.exp ((∑ i : I, a i ^ 2) / 2) := by
  have hbit (t : ℝ) :
      (∑ b : Bool, Real.exp (t * s b)) ≤ 2 * Real.exp (t ^ 2 / 2) := by
    have hu : (Finset.univ : Finset Bool) = {true, false} := by
      ext b
      cases b <;> simp
    calc
      (∑ b : Bool, Real.exp (t * s b)) = 2 * Real.cosh t := by
        rw [hu, Finset.sum_insert (by simp : true ∉ ({false} : Finset Bool)),
          Finset.sum_singleton, Real.cosh_eq]
        simp [s] <;> ring
      _ ≤ 2 * Real.exp (t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (by norm_num)
  calc
    (∑ x : I → Bool, Real.exp (∑ i : I, a i * s (x i))) =
        ∏ i : I, ∑ b : Bool, Real.exp (a i * s b) := by
      simp only [Real.exp_sum]
      exact (Fintype.prod_sum (κ := fun _ : I => Bool)
        (fun (i : I) (b : Bool) => Real.exp (a i * s b))).symm
    _ ≤ ∏ i : I, (2 * Real.exp (a i ^ 2 / 2)) := by
      let p : I → ℝ := fun i => ∑ b : Bool, Real.exp (a i * s b)
      let q : I → ℝ := fun i => 2 * Real.exp (a i ^ 2 / 2)
      have hprod (u : Finset I) :
          0 ≤ (∏ i ∈ u, p i) ∧ (∏ i ∈ u, p i) ≤ ∏ i ∈ u, q i := by
        induction u using Finset.induction_on with
        | empty => simp
        | @insert i u hi ih =>
          simp only [Finset.prod_insert hi]
          have hp : 0 ≤ p i :=
            Finset.sum_nonneg fun b _ => (Real.exp_pos (a i * s b)).le
          have hpq : p i ≤ q i := hbit (a i)
          exact ⟨mul_nonneg hp ih.1,
            mul_le_mul hpq ih.2 ih.1 (hp.trans hpq)⟩
      exact (hprod Finset.univ).2
    _ = (Fintype.card (I → Bool) : ℝ) *
        Real.exp ((∑ i : I, a i ^ 2) / 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      simp only [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
      simp [Fintype.card_fun]

private theorem selected_mean_le {X : Type*} {J : Type*}
    [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
    (T : J → Equiv.Perm X) (pick : X → J) (f : X → ℝ) (r : ℝ)
    (hf : (∑ x : X, Real.exp (f x)) ≤
      (Fintype.card X : ℝ) * Real.exp r) :
    (∑ x : X, f (T (pick x) x)) / (Fintype.card X : ℝ) ≤
      Real.log (Fintype.card J : ℝ) + r := by
  classical
  let c : ℝ := Real.log (Fintype.card J : ℝ) + r
  have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hJ : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hupper : (∑ x : X, Real.exp (f (T (pick x) x))) ≤
      (Fintype.card X : ℝ) * Real.exp c := by
    calc
      (∑ x : X, Real.exp (f (T (pick x) x))) ≤
          ∑ x : X, ∑ j : J, Real.exp (f (T j x)) := by
        refine Finset.sum_le_sum ?_
        intro x _
        exact Finset.single_le_sum
          (f := fun j : J => Real.exp (f (T j x)))
          (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ (pick x))
      _ = ∑ j : J, ∑ x : X, Real.exp (f (T j x)) := by
        rw [Finset.sum_comm]
      _ = ∑ _j : J, ∑ x : X, Real.exp (f x) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact Equiv.sum_comp (T j) (fun x : X => Real.exp (f x))
      _ = (Fintype.card J : ℝ) * (∑ x : X, Real.exp (f x)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card J : ℝ) * ((Fintype.card X : ℝ) * Real.exp r) :=
        mul_le_mul_of_nonneg_left hf hJ.le
      _ = (Fintype.card X : ℝ) * Real.exp c := by
        dsimp only [c]
        rw [Real.exp_add, Real.exp_log hJ]
        ring
  have hcenter : (∑ x : X, (f (T (pick x) x) - c + 1)) ≤
      (Fintype.card X : ℝ) := by
    calc
      (∑ x : X, (f (T (pick x) x) - c + 1)) ≤
          ∑ x : X, Real.exp (f (T (pick x) x) - c) :=
        Finset.sum_le_sum fun x _ => Real.add_one_le_exp _
      _ = (∑ x : X, Real.exp (f (T (pick x) x))) / Real.exp c := by
        simp only [Real.exp_sub, div_eq_mul_inv, Finset.sum_mul]
      _ ≤ (Fintype.card X : ℝ) := (div_le_iff₀ (Real.exp_pos c)).mpr hupper
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at hcenter
  change (∑ x : X, f (T (pick x) x)) / (Fintype.card X : ℝ) ≤ c
  rw [div_le_iff₀ hX, mul_comm c]
  linarith only [hcenter]

theorem bias_bound {I : Type*} {J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (T : J → Equiv.Perm (I → Bool)) (pick : (I → Bool) → J) :
    (∑ i : I, ((∑ x : I → Bool, s (T (pick x) x i)) /
      (Fintype.card (I → Bool) : ℝ)) ^ 2) ≤
      2 * Real.log (Fintype.card J : ℝ) := by
  let b : I → ℝ := fun i =>
    (∑ x : I → Bool, s (T (pick x) x i)) / (Fintype.card (I → Bool) : ℝ)
  let f : (I → Bool) → ℝ := fun y => ∑ i : I, b i * s (y i)
  have hmean := selected_mean_le T pick f ((∑ i : I, b i ^ 2) / 2)
    (cube_exp_bound b)
  have hid : (∑ x : I → Bool, f (T (pick x) x)) /
      (Fintype.card (I → Bool) : ℝ) = ∑ i : I, b i ^ 2 := by
    dsimp only [f]
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← div_eq_mul_inv, ← Finset.mul_sum, mul_div_assoc]
    exact (pow_two (b i)).symm
  rw [hid] at hmean
  change (∑ i : I, b i ^ 2) ≤ 2 * Real.log (Fintype.card J : ℝ)
  linarith only [hmean]

end OrbitLabels
