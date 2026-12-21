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

def weight (w : ℝ) (i : Bool) := if i then w else 1

def kernel (a b c : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then c else b) else (if j then b else a)

def site (F : (S → Bool) → ℝ) (x : S → Bool → ℝ) :=
  ∑ c, F c * ∏ i, x i (c i)

def Z (f : E × Bool ≃ V × S) (F : (S → Bool) → ℝ) (M : Bool → Bool → ℝ) :=
  ∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) *
    ∏ j, M (c (f (j,false))) (c (f (j,true)))

private theorem decompose (a b c w : ℝ) (hc : 0 < c) (ha : c < a) (hd : b^2 < a*c) :
    let u := c-2*b*w+a*w^2
    let D := fun i : Bool => if i then c-b*w else b-a*w
    let g := (a*c-b^2)/u
    0 < u ∧ 0 < g ∧
    ∀ i j, g * weight w i * weight w j + u⁻¹ * D i * D j = kernel a b c i j := by
  intro u D g
  have ha' : 0 < a := lt_trans hc ha
  have hdet : 0 < a*c-b^2 := sub_pos.mpr hd
  have hau : 0 < a*u := by
    have heq : a*u = (a*w-b)^2 + (a*c-b^2) := by
      dsimp [u]
      ring
    rw [heq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hdet
  have hu : 0 < u := by
    by_contra h
    have hnonpos : a*u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha') (le_of_not_gt h)
    exact (not_lt_of_ge hnonpos) hau
  have hg : 0 < g := div_pos hdet hu
  refine ⟨hu, hg, ?_⟩
  intro i j
  cases i <;> cases j <;>
    simp only [g, D, weight, kernel, ite_true, Bool.false_eq_true, ite_false] <;>
    field_simp <;> unfold u <;> ring

theorem critical (F : (S → Bool) → ℝ) [Nonempty S]
    (hp : ∀ c, 0 ≤ F c) (h0 : 0 < F (fun _ => false))
    (hs : ∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c)
    (hf : ∀ c, F (fun i => !(c i)) = F c)
    (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (ha : c < a) (hd : b^2 < a*c) :
    ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      let u := c-2*b*w+a*w^2
      let D := fun i : Bool => if i then c-b*w else b-a*w
      let g := (a*c-b^2)/u
      0 < u ∧ 0 < g ∧
      (∀ i j, g * weight w i * weight w j + u⁻¹ * D i * D j = kernel a b c i j) ∧
      ∀ j : S, site F (fun i => if i = j then D else weight w) = 0 := by
  let j : S := Classical.arbitrary S
  let D := fun w : ℝ => fun k : Bool => if k then c-b*w else b-a*w
  let Y := fun w i => if i = j then D w else weight w
  let f := fun w => site F (Y w)
  have cont (i : S) (k : Bool) : Continuous (fun w => Y w i k) := by
    by_cases h : i = j <;> cases k <;> simp only [Y,h,ite_true,ite_false,Bool.false_eq_true,
      D,weight] <;> fun_prop
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro u _
    exact continuous_const.mul (continuous_finsetProd _ (fun i _ => cont i (u i)))
  have start : 0 < f 0 := by
    apply sum_pos'
    · intro u _
      apply mul_nonneg (hp u)
      apply prod_nonneg
      intro i _
      by_cases h : i = j <;> cases he : u i <;> simp [Y,D,weight,h,hb.le,hc.le]
    · refine ⟨fun _ => false,mem_univ _,mul_pos h0 (prod_pos fun i _ => ?_)⟩
      by_cases h : i = j <;> simp [Y,D,h,weight,hb]
  let flip : Equiv.Perm (S → Bool) := Function.Involutive.toPerm (fun u i => !(u i))
    (by intro u; funext i; simp)
  have prod (u : S → Bool) : (∏ i, Y 1 i (u i)) = D 1 (u j) := by
    rw [prod_eq_single j]
    · simp [Y]
    · intro i _ hi
      simp [Y,hi,weight]
    simp
  have finish : f 1 < 0 := by
    have hsum : 0 < ∑ u, F u :=
      sum_pos' (fun u _ => hp _) ⟨_,mem_univ _,h0⟩
    have eq : f 1 + f 1 = (∑ u, F u) * (c-a) := by
      unfold f site
      conv_lhs => rhs; rw [← Equiv.sum_comp flip]
      rw [← sum_add_distrib,sum_mul]
      apply sum_congr rfl
      intro u _
      rw [prod,prod,show F (flip u) = F u from hf u]
      change F u * D 1 (u j) + F u * D 1 (!(u j)) = _
      cases h : u j <;> simp [D] <;> ring
    linarith only [eq,mul_neg_of_pos_of_neg hsum (sub_neg.mpr ha)]
  obtain ⟨w,⟨h0w,hw⟩,hwf⟩ := intermediate_value_Ioo' zero_le_one cf.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (f 1) (f 0) from ⟨finish,start⟩)
  obtain ⟨h₁,h₂,h₃⟩ := decompose a b c w hc ha hd
  refine ⟨w,h0w,hw,h₁,h₂,h₃,?_⟩
  intro k
  let σ := Equiv.swap k j
  have t (i : S) : σ i = j ↔ i = k := by
    rw [← show σ k = j from Equiv.swap_apply_left k j,σ.injective.eq_iff]
  refine Eq.trans ?_ hwf
  unfold f site
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ ?_
  intro u
  change F u * (∏ i, Y w i (u i)) =
    F (u ∘ σ) * (∏ i, (if i = k then D w else weight w) (u (σ i)))
  rw [hs,← Equiv.prod_comp σ (fun i => Y w i (u i))]
  simp only [Y,t]

end PortField
end
