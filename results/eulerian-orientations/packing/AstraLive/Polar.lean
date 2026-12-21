import AstraLive.Grace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped ComplexConjugate
namespace PortDisk

noncomputable section
open scoped Classical
variable {A : Type} [Fintype A]

def form (F : (A → Bool) → ℂ) (x : A → ℂ) : ℂ :=
  ∑ c, F c * ∏ i, if c i then x i else 1

def diagonal (F : (A → Bool) → ℂ) (x : A → ℂ) (s : Finset A) : ℂ[X] :=
  ∑ c, C (F c) * ∏ i, if c i then (if i ∈ s then X else C (x i)) else 1

private theorem evaluate (F : (A → Bool) → ℂ) (x : A → ℂ) (s : Finset A) (z : ℂ) :
    (diagonal F x s).eval z = form F (fun i => if i ∈ s then z else x i) := by
  simp [diagonal,form,eval_finsetSum,eval_prod,apply_ite]

private theorem degree_bound (F : (A → Bool) → ℂ) (x : A → ℂ) (s : Finset A) :
    (diagonal F x s).natDegree ≤ s.card := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  apply le_trans (natDegree_mul_le)
  rw [natDegree_C,zero_add]
  refine le_trans (natDegree_prod_le ..) (le_trans (b := ∑ i : A, if i ∈ s then 1 else 0) ?_ ?_)
  · apply sum_le_sum
    intro i _
    split_ifs <;> simp_all
  · simp

private theorem term (x : A → ℂ) (s : Finset A) (w z : ℂ) (c : A → Bool) (b : ℂ) :
    let y := fun a => if a ∈ s then z else x a
    let f := fun i => if c i then (if i ∈ s then X else C (x i)) else 1
    (∑ i ∈ s, (b * (∏ j, if c j then Function.update y i w j else 1) -
      b * ∏ j, if c j then y j else 1)) =
      (w-z) * (derivative (C b * ∏ i, f i)).eval z := by
  intro y f
  rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_prod_finset,eval_mul,eval_C,
    eval_finsetSum,mul_sum,mul_sum]
  rw [← sum_subset (subset_univ s) (f := fun i => (w-z) *
    (b * eval z ((∏ j ∈ univ.erase i, f j)*derivative (f i)))) (by
      intro i _ hi
      cases e : c i <;> simp [f,hi,e])]
  apply sum_congr rfl
  intro i hi
  let g := fun j => if c j then y j else 1
  let g' := fun j => if c j then Function.update y i w j else 1
  have rest : (∏ j ∈ univ.erase i, g' j) = ∏ j ∈ univ.erase i, g j := by
    apply prod_congr rfl
    intro j hj
    simp [g',g,(mem_erase.mp hj).1]
  have ev : (∏ j ∈ univ.erase i, f j).eval z = ∏ j ∈ univ.erase i, g j := by
    rw [eval_prod]
    apply prod_congr rfl
    intro j hj
    unfold f g y
    split_ifs <;> simp
  rw [← mul_prod_erase _ g' (mem_univ i),← mul_prod_erase _ g (mem_univ i),
    eval_mul,ev,rest]
  cases h : c i <;> simp only [g',g,f,h,hi,y,Function.update_self,ite_true,Bool.false_eq_true,
    ite_false,derivative_one,derivative_X,eval_zero,eval_one] <;> ring

private theorem change_sum (F : (A → Bool) → ℂ) (x : A → ℂ) (s : Finset A) (w z : ℂ) :
    let p := diagonal F x s
    let y := fun a => if a ∈ s then z else x a
    (∑ i ∈ s, (form F (Function.update y i w) - form F y)) = (w-z) * (derivative p).eval z := by
  intro p y
  unfold form p diagonal
  simp only [← sum_sub_distrib]
  rw [sum_comm,derivative_sum,eval_finsetSum,mul_sum]
  exact sum_congr rfl fun c _ => term x s w z c (F c)

private theorem permute (F : (A → Bool) → ℂ)
    (hs : ∀ (σ : Equiv.Perm A) c, F (c ∘ σ) = F c)
    (x : A → ℂ) (σ : Equiv.Perm A) :
    form F (x ∘ σ) = form F x := by
  unfold form
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ ?_
  intro c
  change F c * (∏ i, if c i then x i else 1) =
    F (c ∘ σ) * (∏ i, if c (σ i) then x (σ i) else 1)
  rw [hs σ c]
  exact congrArg (fun t : ℂ => F c * t)
    (Equiv.prod_comp σ (fun i => if c i then x i else (1 : ℂ))).symm

theorem open_one (F : (A → Bool) → ℂ)
    (hs : ∀ (σ : Equiv.Perm A) c, F (c ∘ σ) = F c)
    (x : A → ℂ) (s : Finset A) (i : A) (hi : i ∈ s) (w z : ℂ) :
    let p := diagonal F x s
    let y := fun a => if a ∈ s then z else x a
    form F (Function.update y i w) =
      p.eval z + (w-z) * (derivative p).eval z / s.card := by
  intro p y
  have equiv (j : A) (hj : j ∈ s) :
      form F (Function.update y j w) = form F (Function.update y i w) := by
    rw [← permute F hs (Function.update y i w) (Equiv.swap i j)]
    congr 1
    funext k
    by_cases hk : k = j
    · subst k
      simp
    by_cases hki : k = i
    · subst k
      simp [y,hk,Ne.symm hk,hi,hj]
    simp [hk,hki,Equiv.swap_apply_of_ne_of_ne hki hk]
  have h : (∑ j ∈ s, (form F (Function.update y j w) - form F y)) =
      (w-z) * (derivative p).eval z := change_sum F x s w z
  rw [sum_congr rfl (fun j hj => congrArg (fun b => b - form F y) (equiv j hj)),
    sum_const,nsmul_eq_mul] at h
  change (s.card:ℂ) * (_ - _) = _ at h
  have he : p.eval z = form F y := evaluate F x s z
  rw [he,← sub_eq_iff_eq_add',eq_div_iff (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i,hi⟩).ne'),mul_comm]
  exact h

theorem polarize (F : (A → Bool) → ℂ)
    (hs : ∀ (σ : Equiv.Perm A) c, F (c ∘ σ) = F c)
    (hd : ∀ z : ℂ, ‖z‖ < 1 → form F (fun _ => z) ≠ 0)
    (x : A → ℂ) (hx : ∀ i, ‖x i‖ < 1) : form F x ≠ 0 := by
  have aux (t : Finset A) (z : ℂ) (hz : ‖z‖ < 1) :
      form F (fun a => if a ∈ t then x a else z) ≠ 0 := by
    induction t using Finset.induction_on generalizing z with
    | empty => simpa using hd z hz
    | @insert i t hi ih =>
      let s := tᶜ
      let p := diagonal F x s
      have h (w : ℂ) (hw : ‖w‖ < 1) : p.eval w ≠ 0 := by
        rw [show p = diagonal F x s from rfl,evaluate]
        simpa [s,ite_not] using ih w hw
      have he := open_one F hs x s i (by simpa [s]) (x i) z
      let y := fun a => if a ∈ s then z else x a
      have eq : (fun a => if a ∈ insert i t then x a else z) = Function.update y i (x i) := by
        funext k
        by_cases hk : k = i
        · subst k; simp
        simp [hk,y,s,ite_not]
      rw [eq,he]
      exact free p s.card (IsAlgClosed.splits _) (degree_bound _ _ _) h _ _ hz (hx i)
  simpa using aux univ 0 (by simp)

end
end PortDisk
