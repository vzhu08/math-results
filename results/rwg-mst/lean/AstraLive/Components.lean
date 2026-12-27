import AstraLive.Restriction
import AstraLive.Forest
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

private theorem final_closed {w : Sample n K} {A : Finset (Fin n)}
    (ha : A ∈ blocks (seen w K)) (t : ℕ) : isClosed (seen w t) A := by
  intro e he
  exact (mem_blocks.mp ha).2.1 e (mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp he).2.1, Nat.le_of_lt_succ (w e).isLt⟩)

/-- Each threshold block is counted by just one final component. -/
private theorem block_fiber {w : Sample n K} {t : ℕ} {B : Finset (Fin n)}
    (hb : B ∈ blocks (seen w t)) :
    ((blocks (seen w K)).filter fun A => B ⊆ A).card = 1 := by
  have hB := mem_blocks.mp hb
  obtain ⟨v, hv⟩ := hB.1
  obtain ⟨A, ⟨ha, hvA⟩, hu⟩ := unique_block (seen w K) v
  have he : B ∩ A = B := hB.2.2 _ inter_subset_left ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩
    (fun e he => by simp only [mem_inter, hB.2.1 e he, final_closed ha t e he])
  have hs : B ⊆ A := fun _ h => (mem_inter.mp (he.symm ▸ h)).2
  apply card_eq_one.mpr
  refine ⟨A, ?_⟩
  ext D
  rw [mem_filter, mem_singleton]
  exact ⟨fun h => hu D ⟨h.1, h.2 hv⟩, by rintro rfl; exact ⟨ha, hs⟩⟩

private theorem sum_restrictions (w : Sample n K) (t : ℕ) :
    (∑ A ∈ blocks (seen w K), (blocks (seen (induce w A) t)).card) =
      (blocks (seen w t)).card := by
  calc
    _ = ∑ A ∈ blocks (seen w K), ((blocks (seen w t)).filter fun B => B ⊆ A).card :=
      sum_congr rfl fun _ ha => restrict_card (final_closed ha t)
    _ = ∑ B ∈ blocks (seen w t), ((blocks (seen w K)).filter fun A => B ⊆ A).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ blocks (seen w t), 1 := sum_congr rfl fun _ hb => block_fiber hb
    _ = _ := by simp

theorem cost_blocks (w : Sample n K) :
    (∑ A ∈ blocks (seen w K), (treeCost (induce w A) : ℝ)) =
    ∑ t ∈ range K, (((blocks (seen w t)).card : ℝ) - ((blocks (seen w K)).card : ℝ)) := by
  calc
    _ = ∑ A ∈ blocks (seen w K), ∑ t ∈ range K,
        (((blocks (seen (induce w A) t)).card : ℝ) - 1) := by
      refine sum_congr rfl ?_
      intro A ha
      have h := (mem_blocks.mp ha).1
      have hs := ((block_induce w K A h).mp ha).2
      rw [seen_final] at hs
      exact kruskal _ (card_pos.mpr h) hs
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro t _
      rw [sum_sub_distrib, ← Nat.cast_sum, sum_restrictions]
      simp

/-- The all-one sample has positive mass. For a singleton the product is empty. -/
theorem connection_pos (p : ℝ) (hn : 0 < n) (hK : 0 < K) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (h : n = 1 ∨ 0 < p) :
    0 < ∑ w : Sample n K, if spans (seen w K) then mass p w else 0 := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  apply sum_pos'
  · intro w _
    split
    · apply prod_nonneg
      intro e _
      split
      · exact sub_nonneg.mpr hp'
      · exact div_nonneg hp hk.le
    · exact le_rfl
  let w : Sample n K := fun _ => ⟨1, Nat.succ_lt_succ hK⟩
  have he (e : Edge n) : e ∈ seen w K := mem_filter.mpr ⟨mem_univ _, one_ne_zero, hK⟩
  have hc : spans (seen w K) := by
    apply (spans_closed _).mpr
    rintro D ⟨x, hx⟩ hD
    apply eq_univ_of_forall
    intro y
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (hD _ (he ⟨(x, y), hxy⟩)).mp hx
    · exact hx
    · exact (hD _ (he ⟨(y, x), hyx⟩)).mpr hx
  refine ⟨w, mem_univ _, ?_⟩
  rw [ite_eq_left hc]
  apply prod_pos
  intro e _
  have hp0 : 0 < p := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with heq | hgt
    · have hlt := e.property
      omega
    · exact h.resolve_left hgt.ne'
  rw [ite_eq_right (show (w e).val ≠ 0 from one_ne_zero)]
  exact div_pos hp0 hk

end RwgMst
