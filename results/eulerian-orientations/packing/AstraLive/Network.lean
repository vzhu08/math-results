import AstraLive.Polar
import AstraLive.Dot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Finset
namespace PortDisk
noncomputable section
open scoped Classical

variable {A V S E : Type} [Fintype A] [Fintype V] [Fintype S] [Fintype E]

theorem product_form (e : V × S ≃ A) (F : V → (S → Bool) → ℂ) (x : A → ℂ) :
    (∑ c : A → Bool, (∏ v, F v (fun i => c (e (v,i)))) *
      ∏ j, if c j then x j else 1) =
      ∏ v, ∑ b : S → Bool, F v b * ∏ i, if b i then x (e (v,i)) else 1 := by
  rw [Fintype.prod_sum]
  let p := (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry V S Bool)
  refine Fintype.sum_equiv p _ _ ?_
  intro c
  rw [← Equiv.prod_comp e (fun j => if c j then x j else 1),
    Fintype.prod_prod_type,← prod_mul_distrib]
  rfl

private theorem pair_sum (K : Bool → Bool → ℂ) (x : Bool → ℂ) :
    (∑ c : Bool → Bool, K (c false) (c true) * ∏ i, if c i then x i else 1) =
      K false false + K true false * x false + K false true * x true +
        K true true * x false * x true := by
  let e : (Bool × Bool) ≃ (Bool → Bool) :=
    { toFun := fun p i => if i then p.2 else p.1
      invFun := fun c => (c false, c true)
      left_inv := by
        intro p
        rfl
      right_inv := by
        intro c
        funext i
        cases i <;> rfl }
  have hB : (univ : Finset Bool) = {false, true} := by
    apply Finset.ext
    intro b
    cases b <;> simp
  rw [← e.sum_comp (fun c : Bool → Bool =>
    K (c false) (c true) * ∏ i, if c i then x i else 1)]
  rw [Fintype.sum_prod_type]
  simp [hB, e]
  ring

theorem network (e : E × Bool ≃ V × S) (F : (S → Bool) → ℂ)
    (hs : ∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c)
    (hd : ∀ z : ℂ, ‖z‖ < 1 → (∑ c, F c * ∏ i, if c i then z else 1) ≠ 0)
    (K : E → Bool → Bool → ℂ) (R : ℝ) (hR : 1 < R)
    (hk : ∀ j u v, ‖u‖ < R → ‖v‖ < R →
      K j false false + K j true false * u + K j false true * v + K j true true * u * v ≠ 0) :
    (∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) *
       ∏ j, K j (c (e (j,false))) (c (e (j,true)))) ≠ 0 := by
  let U := fun c : V × S → Bool => ∏ v, F (fun i => c (v,i))
  let W := fun (j : E) (c : Bool → Bool) => K j (c false) (c true)
  let G := fun c : V × S → Bool => ∏ j, W j (fun b => c (e (j,b)))
  convert! dot U G R hR ?_ ?_ using 1
  · congr!
  · intro x hx
    refine (product_form (Equiv.refl (V × S)) (fun _ => F) x).trans_ne ?_
    exact prod_ne_zero_iff.mpr (fun v _ => polarize F hs hd (fun i => x (v,i))
      (fun i => hx (v,i)))
  · intro y hy
    unfold G
    rw [product_form e W y]
    refine prod_ne_zero_iff.mpr ?_
    intro j _
    unfold W
    convert! (pair_sum (K j) (fun b => y (e (j,b)))).trans_ne
      (hk j _ _ (hy _) (hy _)) using 1
    congr!

end
end PortDisk
