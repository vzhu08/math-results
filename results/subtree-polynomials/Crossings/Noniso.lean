module

public import Crossings.DeckPair

@[expose] public section

namespace Crossings

open SimpleGraph Finset

@[instance_reducible] private def sumAdjDecidable {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)

@[instance_reducible] private def bridgeAdjDecidable {V W : Type} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (left : DecidableRel G.Adj) (right : DecidableRel H.Adj) :
    DecidableRel (bridge G H v w).Adj := by
  letI := left
  letI := right
  letI := sumAdjDecidable G H
  intro a b
  exact decidable_of_iff ((G ⊕g H).Adj a b ∨
    ((a = Sum.inl v ∧ b = Sum.inr w) ∨ (a = Sum.inr w ∧ b = Sum.inl v)) ∧ a ≠ b)
    (by simp only [bridge, sup_adj, edge_adj])

set_option synthInstance.maxSize 1024 in
private instance : DecidableRel grouped.G.Adj := by
  dsimp only [grouped, fork2, seedA, seedB, leftTree, rightTree, Nat.reduceAdd,
    RT.arm, RT.stick, RT.link, RT.leaf]
  repeat first | apply bridgeAdjDecidable | infer_instance

set_option synthInstance.maxSize 1024 in
private instance : DecidableRel mixed.G.Adj := by
  dsimp only [mixed, fork2, seedA, seedB, leftTree, rightTree, Nat.reduceAdd,
    RT.arm, RT.stick, RT.link, RT.leaf]
  repeat first | apply bridgeAdjDecidable | infer_instance

private def adjacentCount {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (p : V → Prop) [DecidablePred p] : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ p w).card

private theorem adjacentCount_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) (p : V → Prop) (q : W → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ w, p w ↔ q (e w)) :
    adjacentCount G v p = adjacentCount H (e v) q := by
  apply card_bijective e e.toEquiv.bijective
  intro w
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr e.map_rel_iff.symm (h w)

private def valence {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  adjacentCount G v (fun _ => True)

private theorem valence_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : valence G v = valence H (e v) :=
  adjacentCount_iso e v (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)

private def degreeThreeNeighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ := adjacentCount G v (fun w => valence G w = 3)

private theorem degreeThreeNeighbors_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : degreeThreeNeighbors G v = degreeThreeNeighbors H (e v) :=
  adjacentCount_iso e v _ _ (fun w => by rw [valence_iso e w])

private def branchNeighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ := adjacentCount G v (fun w => degreeThreeNeighbors G w = 2)

private theorem branchNeighbors_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : branchNeighbors G v = branchNeighbors H (e v) :=
  adjacentCount_iso e v _ _ (fun w => by rw [degreeThreeNeighbors_iso e w])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The AA endpoint has three degree-three neighbors, including two with two degree-three
neighbors of their own. Neither endpoint of the mixed tree has that property. -/
theorem deck_noniso : IsEmpty (grouped.G ≃g mixed.G) := by
  have hdegree : degreeThreeNeighbors grouped.G grouped.v = 3 := by decide +kernel
  have hbranch : branchNeighbors grouped.G grouped.v = 2 := by decide +kernel
  have hno : ∀ w : mixed.V, ¬(degreeThreeNeighbors mixed.G w = 3 ∧
      branchNeighbors mixed.G w = 2) := by decide +kernel
  refine ⟨fun e => hno (e grouped.v) ⟨?_, ?_⟩⟩
  · exact (degreeThreeNeighbors_iso e grouped.v).symm.trans hdegree
  · exact (branchNeighbors_iso e grouped.v).symm.trans hbranch

end Crossings
