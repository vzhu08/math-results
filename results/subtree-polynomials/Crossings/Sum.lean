module

public import Crossings.Basic

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset
variable {V W : Type} [Fintype V] [Fintype W]

private theorem mass_restrict (G : SimpleGraph V) (x : ℝ) (A : Finset V)
    [DecidableEq V] :
    mass G x A = ∑ s ∈ (univ : Finset V).powerset, if s ⊆ A then term G x s else 0 := by
  rw [← sum_filter, mass]
  congr 1
  ext s
  simp

theorem C_sum (G : SimpleGraph V) (H : SimpleGraph W) (x : ℝ) :
    C (G ⊕g H) x = C G x + C H x := by
  classical
  let l : V ↪ V ⊕ W := .inl
  let r : W ↪ V ⊕ W := .inr
  have hl : ∀ a b, (G ⊕g H).Adj (l a) (l b) ↔ G.Adj a b := fun _ _ => sum_adj_inl
  have hr : ∀ a b, (G ⊕g H).Adj (r a) (r b) ↔ H.Adj a b := fun _ _ => sum_adj_inr
  unfold C
  rw [← mass_map l hl x univ, ← mass_map r hr x univ,
    mass_restrict _ _ (univ.map l), mass_restrict _ _ (univ.map r),
    ← sum_add_distrib, mass]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ((G ⊕g H).induce (s : Set (V ⊕ W))).Connected
  · by_cases hL : s ⊆ univ.map l
    · have hn : ¬s ⊆ univ.map r := by
        intro hR
        obtain ⟨⟨v, hv⟩⟩ := h.nonempty
        have ha := hL hv
        have hb := hR hv
        cases v <;> simp [l, r] at ha hb
      rw [ite_eq_left hL, ite_eq_right hn, add_zero]
    · have hR : s ⊆ univ.map r := by
        by_contra hn
        obtain ⟨a, ha, hna⟩ := Finset.not_subset.mp hn
        obtain ⟨b, hb, hnb⟩ := Finset.not_subset.mp hL
        cases a with
        | inr _ => simp [r] at hna
        | inl v =>
          cases b with
          | inl _ => simp [l] at hnb
          | inr w =>
            let φ : ((G ⊕g H).induce (s : Set (V ⊕ W))) →g (G ⊕g H) :=
              ⟨Subtype.val, fun {_ _} he => he⟩
            exact not_reachable_sum_inl_inr (G := G) (H := H) v w
              ((h.preconnected ⟨_, ha⟩ ⟨_, hb⟩).map φ)
      rw [ite_eq_right hL, ite_eq_left hR, zero_add]
  · simp [term, h]

theorem edges_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    Nat.card (G ⊕g H).edgeSet = Nat.card G.edgeSet + Nat.card H.edgeSet := by
  rw [Nat.card_congr (edgeSetSumEquiv (G := G) (H := H)), Nat.card_sum]

end Crossings
