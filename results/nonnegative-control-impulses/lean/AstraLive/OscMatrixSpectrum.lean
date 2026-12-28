import AstraLive.OscMatrixFlow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Data.Multiset.Sort

noncomputable section
namespace NonnegativeControl.OscMatrix
open scoped Matrix.Norms.Operator
open Matrix NormedSpace Polynomial

variable {n : ℕ}

lemma root_iff (A : Sq n ℝ) (z : ℂ) :
    z ∈ (liftM A).charpoly.roots ↔
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n, (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i := by
  rw [Polynomial.mem_roots (liftM A).charpoly_monic.ne_zero]
  change (liftM A).charpoly.eval z = 0 ↔ _
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  have he : scalar (Fin n) z = z • (1 : Sq n ℂ) := Algebra.algebraMap_eq_smul_one z
  rw [he]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
  exact funext_iff

lemma root_band (A : Sq n ℝ) {z : ℂ} (hz : z ∈ (liftM A).charpoly.roots) :
    |z.im| ≤ band A := by
  let S := {b : ℝ | ∃ z : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i : Fin n,
    (∑ j : Fin n, (A i j : ℂ) * v j) = z * v i) ∧ b = |z.im|}
  have hs : S.Finite := by
    apply (((liftM A).charpoly.roots.toFinset.finite_toSet).image (fun u : ℂ => |u.im|)).subset
    rintro _ ⟨u,h,rfl⟩
    exact ⟨u, Multiset.mem_toFinset.mpr ((root_iff A u).mpr h), rfl⟩
  exact le_csSup hs.bddAbove ⟨z, (root_iff A z).mp hz, rfl⟩

def factors (L : List ℂ) : Polynomial ℂ := (L.map (fun z => X - C z)).prod

lemma root_list (A : Sq n ℝ) :
    ∃ L : List ℂ, L.length = n ∧ L.Pairwise (fun a b => a.im ≤ b.im) ∧
      (∀ z ∈ L, |z.im| ≤ band A) ∧ aeval (liftM A) (factors L) = 0 := by
  let M := liftM A
  let p := M.charpoly
  let r := fun z w : ℂ => z.im ≤ w.im
  let : DecidableRel r := fun z w => inferInstanceAs (Decidable (z.im ≤ w.im))
  let : Std.Total r := ⟨fun a b => le_total a.im b.im⟩
  let : IsTrans ℂ r := ⟨fun _ _ _ => le_trans⟩
  let L := List.insertionSort r p.roots.toList
  have hperm : (L : Multiset ℂ) = p.roots :=
    (Multiset.coe_eq_coe.mpr (List.perm_insertionSort r _)).trans p.roots.coe_toList
  have hsplit := IsAlgClosed.splits p
  refine ⟨L, ?_, List.pairwise_insertionSort r _, ?_, ?_⟩
  · have hlen : L.length = p.roots.card := by rw [← hperm, Multiset.coe_card]
    rw [hlen, ← hsplit.natDegree_eq_card_roots]
    exact M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)
  · intro z hz
    apply root_band
    exact hperm ▸ (Multiset.mem_coe.mpr hz)
  · have hfac := hsplit.eq_prod_roots_of_monic M.charpoly_monic
    rw [← hperm, Multiset.map_coe, Multiset.prod_coe] at hfac
    change aeval M (factors L) = 0
    have hfp : factors L = p := hfac.symm
    rw [hfp]
    exact M.aeval_self_charpoly

end NonnegativeControl.OscMatrix
