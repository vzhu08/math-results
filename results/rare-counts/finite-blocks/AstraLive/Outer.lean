import AstraLive.Projection
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]


namespace OuterAux

variable {K : Type} [Fintype K] [DecidableEq K]
variable (μ : Law J A) (ν : Law K A)

def pair : Law (J ⊕ K) A where
  p := Sum.elim μ.p ν.p
  nn := by
    rintro (j | j) a
    · exact μ.nn j a
    · exact ν.nn j a
  norm := by
    rintro (j | j)
    · exact μ.norm j
    · exact ν.norm j

def lift (f : (J → A) → (K → A) → ℝ) (u : J ⊕ K → A) :=
  f (fun j => u (.inl j)) (fun j => u (.inr j))

/-- Factor the expectation on the disjoint union of the two input blocks. -/
theorem avg_pair (f : (J ⊕ K → A) → ℝ) :
    (pair μ ν).avg f = μ.avg (fun x => ν.avg (fun y => f (Sum.elim x y))) := by
  simp only [Law.avg, mul_sum, ← mul_assoc]
  rw [← sum_product']
  symm
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow J K A).symm _ _ ?_
  rintro ⟨x, y⟩
  change μ.weight x * ν.weight y * f (Sum.elim x y) =
    (pair μ ν).weight (Sum.elim x y) * f (Sum.elim x y)
  unfold Law.weight
  rw [Fintype.prod_sum_type]
  rfl

def first (J K : Type) [Fintype J] : Finset (J ⊕ K) := univ.disjSum ∅

/-- Conditioning on all coordinates in the first block averages out the second. -/
theorem conditional (f : (J → A) → (K → A) → ℝ) :
    (pair μ ν).proj (first J K) (lift f) =
      fun u => ν.avg (f (fun j => u (.inl j))) := by
  funext u
  unfold Law.proj
  rw [avg_pair]
  simp only [lift, mix, first, inl_mem_disjSum, inr_mem_disjSum, mem_univ,
    notMem_empty, ite_true, ite_false, Sum.elim_inr]
  exact ProductAux.const μ _

theorem energy_cond (f : (J → A) → (K → A) → ℝ) :
    (pair μ ν).energy ((pair μ ν).proj (first J K) (lift f)) =
      μ.energy (fun x => ν.avg (f x)) := by
  rw [conditional, Law.energy, avg_pair]
  simp only [Sum.elim_inl, ProductAux.const]
  rfl

theorem var_cond (f : (J → A) → (K → A) → ℝ) :
    (pair μ ν).var ((pair μ ν).proj (first J K) (lift f)) =
      μ.var (fun x => ν.avg (f x)) := by
  rw [Law.var, energy_cond, conditional, avg_pair]
  simp only [Sum.elim_inl, ProductAux.const]
  rfl

end OuterAux

open OuterAux

theorem outer {K : Type} [Fintype K] [DecidableEq K]
    (μ : Law J A) (ν : Law K A) (B : I → Finset J) (D : I → Finset K) (k : ℕ)
    (hk : ∀ j, (users B j).card ≤ k) (hk' : ∀ j, (users D j).card ≤ k)
    (f : I → (J → A) → (K → A) → ℝ)
    (hx : ∀ i y, Local (B i) (fun x => f i x y))
    (hy : ∀ i x, Local (D i) (f i x))
    (hi : ∀ i x y, f i x y = 0 ∨ f i x y = 1)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    μ.var (fun x => ν.avg (pgf (fun i => f i x) z)) ≤
      (2:ℝ)^k * ∑ i, μ.energy (fun x => ν.avg (f i x)) := by
  let C := fun i => (B i).disjSum (D i)
  have hC : ∀ j, (users C j).card ≤ k := by
    rintro (j | j)
    · simpa [C, users] using hk j
    · simpa [C, users] using hk' j
  have loc (i : I) : Local (C i) (lift (f i)) := by
    intro u v h
    unfold lift
    refine Eq.trans (hx i _ _ (fun j => v (.inl j)) ?_) (hy i _ _ _ ?_)
    · exact fun j hj => h (.inl j) (inl_mem_disjSum.mpr hj)
    · exact fun j hj => h (.inr j) (inr_mem_disjSum.mpr hj)
  have h := projected_pgf (pair μ ν) C k hC (fun i => lift (f i)) loc
    (fun i u => hi i _ _) z hz hz' (first J K)
  have he : pgf (fun i => lift (f i)) z = lift (fun x => pgf (fun i => f i x) z) := rfl
  simpa only [he, var_cond, energy_cond] using h

end ReadK
