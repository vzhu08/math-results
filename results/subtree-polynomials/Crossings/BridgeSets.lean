module

public import Crossings.Bridge

@[expose] public section

namespace Crossings

open SimpleGraph Finset

variable {V W : Type}

private theorem reachable_of_projected_walk {A B : Type} {K : SimpleGraph A} {L : SimpleGraph B}
    (f : A → B) (step : ∀ a b, K.Adj a b → L.Reachable (f a) (f b))
    {a b : A} (p : K.Walk a b) : L.Reachable (f a) (f b) := by
  induction p with
  | nil => exact Reachable.rfl
  | cons hadj _ ih => exact (step _ _ hadj).trans ih

/-- A connected vertex set meeting both sides of a bridge contains both endpoints and is
connected within each side. -/
theorem bridge_sets (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (s : Finset V) (t : Finset W) (hs : s.Nonempty) (ht : t.Nonempty) :
    ((bridge G H v w).induce (s.disjSum t : Set (V ⊕ W))).Connected ↔
      (G.induce (s : Set V)).Connected ∧ (H.induce (t : Set W)).Connected ∧ v ∈ s ∧ w ∈ t := by
  let e : (s : Set V) ⊕ (t : Set W) ≃ (s.disjSum t : Set (V ⊕ W)) :=
    { toFun := fun
        | .inl a => ⟨.inl a.val, inl_mem_disjSum.mpr a.property⟩
        | .inr b => ⟨.inr b.val, inr_mem_disjSum.mpr b.property⟩
      invFun := fun
        | ⟨.inl a, ha⟩ => .inl ⟨a, inl_mem_disjSum.mp ha⟩
        | ⟨.inr b, hb⟩ => .inr ⟨b, inr_mem_disjSum.mp hb⟩
      left_inv := by rintro (a | b) <;> rfl
      right_inv := by rintro ⟨a | b, hab⟩ <;> rfl }
  let K := ((bridge G H v w).induce (s.disjSum t : Set (V ⊕ W))).comap e
  let iso : K ≃g (bridge G H v w).induce (s.disjSum t : Set (V ⊕ W)) := ⟨e, Iff.rfl⟩
  have hLL (a b : (s : Set V)) :
      K.Adj (.inl a) (.inl b) ↔ (G.induce (s : Set V)).Adj a b := by
    change (bridge G H v w).Adj (.inl a.val) (.inl b.val) ↔ G.Adj a.val b.val
    simp [bridge, edge_adj]
  have hRR (a b : (t : Set W)) :
      K.Adj (.inr a) (.inr b) ↔ (H.induce (t : Set W)).Adj a b := by
    change (bridge G H v w).Adj (.inr a.val) (.inr b.val) ↔ H.Adj a.val b.val
    simp [bridge, edge_adj]
  have hLR (a : (s : Set V)) (b : (t : Set W)) :
      K.Adj (.inl a) (.inr b) ↔ a.val = v ∧ b.val = w := by
    change (bridge G H v w).Adj (.inl a.val) (.inr b.val) ↔ _
    simp [bridge, edge_adj]
  have hRL (a : (t : Set W)) (b : (s : Set V)) :
      K.Adj (.inr a) (.inl b) ↔ b.val = v ∧ a.val = w := by
    rw [K.adj_comm, hLR]
  rw [← iso.connected_iff]
  constructor
  · intro hK
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    obtain ⟨p⟩ := hK.preconnected (.inl ⟨a, ha⟩) (.inr ⟨b, hb⟩)
    have hside : ∀ x : (s : Set V) ⊕ (t : Set W),
        x ∉ Set.range Sum.inl ↔ x ∈ Set.range Sum.inr := by simp
    obtain ⟨⟨dart, hadj⟩, _, hfst, hsnd⟩ :=
      p.exists_boundary_dart (Set.range Sum.inl) (by simp) (by simp)
    obtain ⟨a', ha'⟩ := hfst
    obtain ⟨b', hb'⟩ := (hside _).mp hsnd
    rw [← ha', ← hb'] at hadj
    obtain ⟨hv, hw⟩ := (hLR _ _).mp hadj
    have hvs : v ∈ s := hv ▸ a'.property
    have hwt : w ∈ t := hw ▸ b'.property
    let v' : (s : Set V) := ⟨v, hvs⟩
    let w' : (t : Set W) := ⟨w, hwt⟩
    let left : (s : Set V) ⊕ (t : Set W) → (s : Set V) := Sum.elim id (fun _ => v')
    let right : (s : Set V) ⊕ (t : Set W) → (t : Set W) := Sum.elim (fun _ => w') id
    have hleft (a b) (hadj : K.Adj a b) : (G.induce (s : Set V)).Reachable (left a) (left b) := by
      rcases a with a | a <;> rcases b with b | b
      · exact ((hLL _ _).mp hadj).reachable
      · have heq : a = v' := Subtype.ext ((hLR _ _).mp hadj).1
        simp [left, heq]
      · have heq : b = v' := Subtype.ext ((hRL _ _).mp hadj).1
        simp [left, heq]
      · exact Reachable.rfl
    have hright (a b) (hadj : K.Adj a b) : (H.induce (t : Set W)).Reachable (right a) (right b) := by
      rcases a with a | a <;> rcases b with b | b
      · exact Reachable.rfl
      · have heq : b = w' := Subtype.ext ((hLR _ _).mp hadj).2
        simp [right, heq]
      · have heq : a = w' := Subtype.ext ((hRL _ _).mp hadj).2
        simp [right, heq]
      · exact ((hRR _ _).mp hadj).reachable
    let _ : Nonempty (s : Set V) := ⟨v'⟩
    let _ : Nonempty (t : Set W) := ⟨w'⟩
    refine ⟨⟨?_⟩, ⟨?_⟩, hvs, hwt⟩
    · intro a b
      obtain ⟨p⟩ := hK.preconnected (.inl a) (.inl b)
      exact reachable_of_projected_walk left hleft p
    · intro a b
      obtain ⟨p⟩ := hK.preconnected (.inr a) (.inr b)
      exact reachable_of_projected_walk right hright p
  · rintro ⟨hG, hH, hv, hw⟩
    let v' : (s : Set V) := ⟨v, hv⟩
    let w' : (t : Set W) := ⟨w, hw⟩
    have hbridge : K = bridge (G.induce (s : Set V)) (H.induce (t : Set W)) v' w' := by
      ext a b
      rcases a with a | a <;> rcases b with b | b
      · exact (hLL a b).trans (by simp [bridge, edge_adj])
      · exact (hLR a b).trans (by simp [bridge, edge_adj, v', w', Subtype.ext_iff])
      · exact (hRL a b).trans (by simp [bridge, edge_adj, v', w', Subtype.ext_iff, and_comm])
      · exact (hRR a b).trans (by simp [bridge, edge_adj])
    rw [hbridge]
    exact hG.sum_sup_edge hH

end Crossings
