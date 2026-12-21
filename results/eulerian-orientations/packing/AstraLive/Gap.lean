import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Polynomial Finset
namespace PortField
noncomputable section
open scoped Classical
variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E]

def localForm (F : (S → Bool) → ℂ) (x : S → Bool → ℂ) :=
  ∑ c, F c * ∏ i, x i (c i)

def total (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ) (K : E → Bool → Bool → ℂ) :=
  ∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) *
    ∏ j, K j (c (e (j,false))) (c (e (j,true)))

def series (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (W D : Bool → ℂ) (g : ℂ) (h : E → ℂ) : ℂ[X] :=
  ∑ s ∈ (univ : Finset E).powerset,
    C (((∏ j ∈ s, h j) * (∏ _j ∈ sᶜ, g)) *
      ∏ v, localForm F (fun i => if (e.symm (v,i)).1 ∈ s then D else W)) * X ^ s.card

theorem rank_one (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (x : V × S → Bool → ℂ) (a : E → ℂ) :
    total e F (fun j b c => a j * x (e (j,false)) b * x (e (j,true)) c) =
      (∏ j, a j) * ∏ v, localForm F (fun i => x (v,i)) := by
  unfold total localForm
  rw [Fintype.prod_sum,mul_sum]
  refine Fintype.sum_equiv (Equiv.curry V S Bool) _ _ ?_
  intro c
  have ports : (∏ j, x (e (j,false)) (c (e (j,false))) *
      x (e (j,true)) (c (e (j,true)))) = ∏ v, ∏ i, x (v,i) (c (v,i)) := by
    have hh := Equiv.prod_comp e (fun u => x u (c u))
    rw [Fintype.prod_prod_type,Fintype.prod_prod_type] at hh
    refine Eq.trans ?_ hh
    exact prod_congr rfl fun j _ => by rw [Fintype.prod_bool,mul_comm]
  have ec : Function.curry c = fun v i => c (v,i) := rfl
  simp only [Equiv.curry_apply,ec,prod_mul_distrib] at ports ⊢
  rw [← ports]
  ring

private theorem coeff_term (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (W D : Bool → ℂ) (g : ℂ) (h : E → ℂ) (z : ℂ) (s : Finset E) :
    ((∏ j ∈ s, h j) * (∏ _j ∈ sᶜ, g)) *
      (∏ v, localForm F (fun i => if (e.symm (v,i)).1 ∈ s then D else W)) * z ^ s.card =
      total e F (fun j b c => if j ∈ s then z * h j * D b * D c else g * W b * W c) := by
  let x := fun p : V × S => if (e.symm p).1 ∈ s then D else W
  let a := fun j => if j ∈ s then z * h j else g
  have eq : (fun j b c => if j ∈ s then z * h j * D b * D c else g * W b * W c) =
      (fun j b c => a j * x (e (j,false)) b * x (e (j,true)) c) := by
    funext j b c
    by_cases hj : j ∈ s <;> simp [a,x,hj]
  have ha : (∏ j, a j) = z^s.card * (∏ j ∈ s, h j) * ∏ _j ∈ sᶜ, g := by
    rw [← prod_mul_prod_compl s a]
    have hs : (∏ j ∈ s, a j) = ∏ j ∈ s, z*h j :=
      prod_congr rfl fun j hj => ite_eq_left hj
    have ht : (∏ j ∈ sᶜ, a j) = ∏ _j ∈ sᶜ, g :=
      prod_congr rfl fun j hj => ite_eq_right (mem_compl.mp hj)
    rw [hs,ht,prod_mul_distrib,prod_const]
  rw [eq,rank_one,ha]
  unfold x
  ring

theorem expand (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (W D : Bool → ℂ) (g : ℂ) (h : E → ℂ) (z : ℂ) :
    (series e F W D g h).eval z =
      total e F (fun j b c => g * W b * W c + z * h j * D b * D c) := by
  unfold series
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X,coeff_term]
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [← mul_sum]
  congr 1
  simp_rw [add_comm (g * W _ * W _)]
  rw [prod_add]
  apply sum_congr rfl
  intro s _
  rw [← prod_mul_prod_compl s]
  congr 1
  · exact prod_congr rfl fun j hj => ite_eq_left hj
  · simp only [compl_eq_univ_sdiff]
    exact prod_congr rfl fun j hj => ite_eq_right (mem_sdiff.mp hj).2

theorem gap (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (W D : Bool → ℂ) (g : ℂ) (h : E → ℂ) (K : ℕ)
    (hd : ∀ j : S, localForm F (fun i => if i = j then D else W) = 0)
    (hs : ∀ s : Finset E, s.Nonempty → s.card ≤ K → (∀ j ∈ s, h j ≠ 0) →
      ∃ v : V, ∃ j : S, ∀ i : S, (e.symm (v,i)).1 ∈ s ↔ i = j) :
    let p := series e F W D g h
    p.natDegree ≤ Fintype.card E ∧
      ∀ k : ℕ, 0 < k → k ≤ K → p.coeff k = 0 := by
  intro p
  constructor
  · unfold p series
    apply natDegree_sum_le_of_forall_le
    intro s _
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact card_le_univ s)
  intro k hk hle
  unfold p series
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro s _
  rw [coeff_C_mul_X_pow]
  split
  next he =>
    subst k
    by_cases good : ∀ j ∈ s, h j ≠ 0
    · obtain ⟨v,j,hj⟩ := hs s (card_pos.mp hk) hle good
      rw [prod_eq_zero (mem_univ v) (by simp only [hj]; exact hd j),mul_zero]
    · push Not at good
      obtain ⟨j,hj,hz⟩ := good
      rw [prod_eq_zero hj hz,zero_mul,zero_mul]
  next => rfl

end
end PortField
