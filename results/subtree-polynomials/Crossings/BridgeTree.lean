module

public import Crossings.Bridge

@[expose] public section

namespace Crossings
open SimpleGraph

/-- Joining two finite trees by a single edge gives a tree. -/
theorem bridge_tree {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) (hg : G.IsTree) (hh : H.IsTree) :
    (bridge G H v w).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨hg.connected.sum_sup_edge hh.connected, ?_⟩
  have hne : (Sum.inl v : V ⊕ W) ≠ Sum.inr w := by simp
  have hnew : s(Sum.inl v, Sum.inr w) ∉ (G ⊕g H).edgeSet := by simp
  have he : Nat.card (bridge G H v w).edgeSet = Nat.card (G ⊕g H).edgeSet + 1 := by
    simp only [Nat.card_coe_set_eq, bridge, edgeSet_sup, edgeSet_edge_of_ne hne]
    rw [Set.union_comm, Set.singleton_union, Set.ncard_insert_of_notMem hnew]
  rw [he, edges_sum, Nat.card_sum, ← hg.ncard_edgeSet_add_one, ← hh.ncard_edgeSet_add_one]
  simp only [Nat.card_coe_set_eq]
  omega

end Crossings
