import AstraLive.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace VertexSample.ExposureAux
open Finset

/-- The signed conditional row, with accepted set A and untested set V. -/
def row (x : ℝ) (f : Obs) (G : Graph) (A V : Finset ℕ) : ℝ :=
  ∑ S ∈ V.powerset, x ^ S.card * (1-x) ^ (V.card - S.card) *
    f (induced G (A ∪ S))

variable {x : ℝ} {f : Obs} {G : Graph} {A V : Finset ℕ}

theorem branch {i : ℕ} (hi : i ∉ V) :
    row x f G A (insert i V) =
      (1-x) * row x f G A V + x * row x f G (insert i A) V := by
  unfold row
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro S hS
    have hc := card_le_card (mem_powerset.mp hS)
    rw [card_insert_of_notMem hi,
        show V.card + 1 - S.card = V.card - S.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl ?_
    intro S hS
    have hiS := notMem_mono (mem_powerset.mp hS) hi
    rw [card_insert_of_notMem hi, card_insert_of_notMem hiS, Nat.add_sub_add_right,
      union_insert, insert_union, pow_succ]
    ring

theorem terminal (h : ∀ S ⊆ V, induced G (A ∪ S) = induced G A) :
    row x f G A V = f (induced G A) := by
  induction V using Finset.induction_on generalizing A with
  | empty => simp [row]
  | @insert i V hi ih =>
    have ha : induced G (insert i A) = induced G A := by
      simpa using h {i} (by simp)
    have hb : ∀ S ⊆ V, induced G (insert i A ∪ S) = induced G (insert i A) := by
      intro S hS
      rw [ha, insert_union, ← union_insert]
      exact h _ (insert_subset_insert i hS)
    rw [branch hi, ih (fun S hS => h S (hS.trans (subset_insert i V))), ih hb, ha]
    ring

theorem more {B : Finset ℕ} (h : A ⊆ B) :
    verts (induced G A) ⊆ verts (induced G B) := by
  intro i hi
  obtain ⟨e, he, hs⟩ := mem_biUnion.mp hi
  obtain ⟨hg, ha⟩ := mem_filter.mp he
  exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hg, ha.trans h⟩, hs⟩

theorem certify {e : Finset ℕ} (he : e ∈ G) (hne : ¬ e ⊆ A) :
    (verts (induced G A)).card < (verts (induced G (A ∪ (e \ A)))).card := by
  refine card_lt_card ⟨more subset_union_left, ?_⟩
  intro h
  apply hne
  intro i hi
  have hu : e ⊆ A ∪ (e \ A) := by
    intro j hj
    by_cases hjA : j ∈ A
    · exact mem_union.mpr (.inl hjA)
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hj, hjA⟩))
  have hi' : i ∈ verts (induced G (A ∪ (e \ A))) :=
    mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hu⟩, hi⟩
  obtain ⟨b, hb, hbi⟩ := mem_biUnion.mp (h hi')
  exact (mem_filter.mp hb).2 hbi

end VertexSample.ExposureAux
