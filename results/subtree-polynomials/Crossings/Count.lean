module

public import Crossings.BridgeCount
public import Crossings.BridgeSets

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset
open scoped Classical
variable {V W : Type}
variable (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) (x : ℝ)

theorem split_term (s : Finset V) (t : Finset W) :
    term (bridge G H v w) x (s.disjSum t) =
    (if t = ∅ then term G x s else 0) + (if s = ∅ then term H x t else 0) +
      atRoot G v x s * atRoot H w x t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [bridge_right]
    simp
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [bridge_left]
    simp
  rw [ite_eq_right ht.ne_empty, ite_eq_right hs.ne_empty, zero_add, zero_add]
  unfold atRoot term
  rw [bridge_sets G H v w s t hs ht, card_disjSum, pow_add]
  by_cases hv : v ∈ s <;> by_cases hw : w ∈ t <;>
    by_cases h : (G.induce (s : Set V)).Connected <;> simp [hv, hw, h]

private theorem split_root (s : Finset V) (t : Finset W) :
    atRoot (bridge G H v w) (Sum.inl v) x (s.disjSum t) =
    (if t = ∅ then atRoot G v x s else 0) + (if s = ∅ then (0 : ℝ) else 0) +
      atRoot G v x s * atRoot H w x t := by
  by_cases hv : v ∈ s
  · have hs : s ≠ ∅ := ne_empty_of_mem hv
    simp only [atRoot, inl_mem_disjSum, ite_eq_left hv, split_term, ite_eq_right hs]
  · simp [atRoot, hv]

variable [Fintype V] [Fintype W]

theorem C_bridge :
    C (bridge G H v w) x = C G x + C H x + rooted G v x * rooted H w x := by
  unfold C mass rooted
  rw [split_sum]
  simp only [split_term]
  exact collapse _ _ _ _

theorem rooted_bridge :
    rooted (bridge G H v w) (Sum.inl v) x = rooted G v x * (1 + rooted H w x) := by
  unfold rooted
  rw [split_sum]
  simp only [split_root]
  rw [collapse (atRoot G v x) (atRoot G v x) (fun _ : Finset W => 0) (atRoot H w x)]
  simp [mul_add]

end Crossings
