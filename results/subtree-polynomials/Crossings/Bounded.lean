module

public import Crossings.Bridge

@[expose] public section

namespace Crossings
open SimpleGraph

/-- The marked vertex has degree at most `n`, and all other degrees are at most four. -/
def Bound {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) : Prop :=
  Nat.card (G.neighborSet v) ≤ n ∧ ∀ u, u ≠ v → Nat.card (G.neighborSet u) ≤ 4

private theorem ncard_neighborSet_addEdge {U : Type} [Finite U] [DecidableEq U] {G : SimpleGraph U}
    {a b : U} (hne : a ≠ b) (hn : ¬G.Adj a b) (u : U) :
    ((G ⊔ edge a b).neighborSet u).ncard =
      (G.neighborSet u).ncard + if u = a ∨ u = b then 1 else 0 := by
  classical
  rw [neighborSet_sup]
  by_cases ha : u = a
  · subst u
    have he : (edge a b).neighborSet a = {b} := by
      ext z
      simp [mem_neighborSet, edge_adj, hne]
      grind
    rw [he, Set.union_comm, Set.singleton_union, Set.ncard_insert_of_notMem hn]
    simp
  · by_cases hb : u = b
    · subst u
      have he : (edge a b).neighborSet b = {a} := by
        ext z
        simp [mem_neighborSet, edge_adj, hne.symm]
        grind
      have hn' : a ∉ G.neighborSet b := fun h => hn ((G.mem_neighborSet b a).mp h).symm
      rw [he, Set.union_comm, Set.singleton_union, Set.ncard_insert_of_notMem hn']
      simp
    · have he : (edge a b).neighborSet u = ∅ := by
        ext z
        simp [mem_neighborSet, edge_adj, ha, hb]
      simp [he, ha, hb]

/-- Linking two rooted graphs increases each marked degree by one. -/
theorem bridge_bound {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {v : V} {w : W} {m : ℕ} (hg : Bound G v m)
    (hh : Bound H w 3) : Bound (bridge G H v w) (Sum.inl v) (m + 1) := by
  classical
  have hne : (Sum.inl v : V ⊕ W) ≠ Sum.inr w := by simp
  have hn : ¬(G ⊕g H).Adj (Sum.inl v) (Sum.inr w) := by simp
  have hl (u : V) : Nat.card ((bridge G H v w).neighborSet (Sum.inl u)) =
      Nat.card (G.neighborSet u) + if u = v then 1 else 0 := by
    rw [Nat.card_coe_set_eq, bridge, ncard_neighborSet_addEdge hne hn,
      neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    simp only [Nat.card_coe_set_eq, Sum.inl.injEq, reduceCtorEq, or_false]
  have hr (u : W) : Nat.card ((bridge G H v w).neighborSet (Sum.inr u)) =
      Nat.card (H.neighborSet u) + if u = w then 1 else 0 := by
    rw [Nat.card_coe_set_eq, bridge, ncard_neighborSet_addEdge hne hn,
      neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
    simp only [Nat.card_coe_set_eq, Sum.inr.injEq, reduceCtorEq, false_or]
  constructor
  · rw [hl, ite_eq_left rfl]
    exact Nat.add_le_add_right hg.1 1
  · rintro (u | u) hu
    · have h : u ≠ v := fun e => hu (congrArg Sum.inl e)
      rw [hl, ite_eq_right h, Nat.add_zero]
      exact hg.2 u h
    · by_cases h : u = w
      · subst u
        rw [hr, ite_eq_left rfl]
        exact Nat.add_le_add_right hh.1 1
      · rw [hr, ite_eq_right h, Nat.add_zero]
        exact hh.2 u h

end Crossings
