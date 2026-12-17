import AstraLive.Stationary
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical
open Finset Real
namespace PortField

variable {S V E : Type} [Fintype S] [Fintype V] [Fintype E]

abbrev Mat := Bool → Bool → ℝ

def act (F : (S → Bool) → ℝ) (A : Mat) (d : S → Bool) : ℝ :=
  ∑ c, F c * ∏ i, A (c i) (d i)

def sandwich (A B : Mat) (i j : Bool) : ℝ :=
  ∑ k, ∑ l, A i k * B k l * A j l

private theorem pair (A B : Mat) (i j : Bool) :
    (∑ d : Bool → Bool, (∏ b, A (if b then j else i) (d b)) * B (d false) (d true)) =
      sandwich A B i j := by
  let e : (Bool → Bool) ≃ Bool × Bool :=
    { toFun := fun d => (d false, d true)
      invFun := fun p b => if b then p.2 else p.1
      left_inv := by
        intro d
        funext b
        cases b <;> rfl
      right_inv := by
        intro p
        rfl }
  have hu : (univ : Finset Bool) = {false, true} := by
    apply Finset.ext
    intro b
    cases b <;> simp
  calc
    _ = ∑ p : Bool × Bool, A i p.1 * B p.1 p.2 * A j p.2 := by
      refine Fintype.sum_equiv e _ _ ?_
      intro d
      rw [hu, Finset.prod_insert (by simp : false ∉ ({true} : Finset Bool)),
        Finset.prod_singleton]
      exact mul_right_comm (A i (d false)) (A j (d true)) (B (d false) (d true))
    _ = sandwich A B i j := by
      unfold sandwich
      rw [Fintype.sum_prod_type]

private theorem tile {P : Type} [Fintype P] [DecidableEq S] [DecidableEq P]
    (e : V × S ≃ P) (F : V → (S → Bool) → ℝ) (x : P → Bool → ℝ) :
    (∏ v, ∑ b : S → Bool, F v b * ∏ i, x (e (v,i)) (b i)) =
      ∑ c : P → Bool, (∏ v, F v (fun i => c (e (v,i)))) * ∏ j, x j (c j) := by
  symm
  rw [Fintype.prod_sum]
  let p := (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry V S Bool)
  refine Fintype.sum_equiv p _ _ ?_
  intro c
  rw [← Equiv.prod_comp e (fun j => x j (c j)),Fintype.prod_prod_type,← prod_mul_distrib]
  rfl

theorem site_act (F : (S → Bool) → ℝ) (A : Mat) (x : S → Bool → ℝ) :
    site (act F A) x = site F (fun i a => ∑ b, A a b * x i b) := by
  unfold site act
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_assoc,prod_mul_distrib]

theorem sym_act (F : (S → Bool) → ℝ) (A : Mat)
    (hs : ∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c) (σ : Equiv.Perm S) (c : S → Bool) :
    act F A (c ∘ σ) = act F A c := by
  unfold act
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ ?_
  intro u
  change F u * (∏ i, A (u i) (c i)) = F (u ∘ σ) * ∏ i, A (u (σ i)) (c (σ i))
  rw [hs,← Equiv.prod_comp σ (fun i => A (u i) (c i))]

theorem push (f : E × Bool ≃ V × S) (F : (S → Bool) → ℝ) (A B : Mat) :
    Z f (act F A) B = Z f F (sandwich A B) := by
  have e (d : V × S → Bool) : (∏ v, act F A (fun i => d (v,i))) =
      ∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) * ∏ i, A (c i) (d i) :=
    tile (Equiv.refl (V × S)) (fun _ => F) (fun i b => A b (d i))
  unfold Z
  simp only [e,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp only [mul_assoc,← mul_sum]
  congr 1
  have t := tile f (fun _ d => B (d false) (d true)) (fun i b => A (c i) b)
  convert t.symm using 1
  · apply sum_congr rfl
    intro d _
    exact mul_comm _ _
  apply prod_congr rfl
  intro j _
  rw [← pair]
  apply sum_congr rfl
  intro d _
  rw [mul_comm]
  congr 1

end PortField
end
