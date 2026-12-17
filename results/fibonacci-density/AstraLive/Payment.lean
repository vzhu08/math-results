import AstraLive.Route

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

theorem charging {q : ℝ} (hq : 1 < q) :
    ∃ C : ℕ, ∀ u : ℕ → ℝ, Growth u q → ∀ (I : Finset ℕ) (B : Values),
      2*(both (I.image u) B).card + 2*(plus (I.image u) B).card ≤
        2*(I.card*B.card) + (repeated (I.image u) B).card + C*cost B.card := by
  obtain ⟨p⟩ := choose_scale hq
  obtain ⟨H,hh⟩ := close_labels hq p.K
  obtain ⟨T,ht⟩ := translates hq
  let M := 8*p.L^4+256+1
  let N := H+1 + M + M + (T+1)
  refine ⟨4+4*p.L*N,fun u hu I B => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl|ne
  · simp [both,diff,plus]
  obtain ⟨a,ha,hm⟩ := assignment p hu I ne B
  have hc := root (hh u hu B id Function.injective_id)
  have hs := same_bound u I B a T (fun D z => ht u hu D id Function.injective_id z)
  have hb : (bad u p.K I B a).card ≤ N * cost B.card := by
    let D := misses B (tag u p.K I) a
    let E := hits B id (close u p.K)
    have h₁ := card_union_le E D
    have h₂ := card_union_le (E ∪ D) (D.image Prod.swap)
    have h₃ := card_union_le (E ∪ D ∪ D.image Prod.swap) (same u I B a)
    have h₄ : (D.image Prod.swap).card ≤ D.card := card_image_le
    change D.card ≤ M * cost B.card at hm
    change E.card ≤ (H+1) * cost B.card at hc
    change (E ∪ D ∪ D.image Prod.swap ∪ same u I B a).card ≤ _
    unfold N
    rw [add_mul,add_mul,add_mul]
    omega
  have hc' := charge (B := B) (z := u ∘ a) (S := I.image u)
    (fun x _ => mem_image.mpr ⟨a x,ha x,rfl⟩)
  rw [card_image_of_injective I (monotone p hu).injective] at hc'
  have hob := overlap p hu a I B
  have hs' := Nat.mul_le_mul_left (2*p.L) hb
  have hmul : (4+4*p.L*N)*cost B.card =
      4*cost B.card + 2*(2*p.L*(N*cost B.card)) := by ring
  rw [hmul]
  have := cost_le B.card
  omega

end
end FibSums.Charge
