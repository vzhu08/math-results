import AstraLive.Base

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

private abbrev enum (A : Finset (Fin n)) := (A.orderEmbOfFin rfl).toEmbedding

private theorem enum_univ (A : Finset (Fin n)) : univ.map (enum A) = A := by
  rw [map_eq_image]
  exact A.image_orderEmbOfFin_univ rfl

private theorem subset_enum {A B : Finset (Fin n)} (h : B ⊆ A) :
    ∃ D : Finset (Fin A.card), B = D.map (enum A) := by
  obtain ⟨D, _, hd⟩ := subset_map_iff.mp (show B ⊆ univ.map (enum A) by
    rw [enum_univ]
    exact h)
  exact ⟨D, hd⟩

private theorem enum_subset (A : Finset (Fin n)) (D : Finset (Fin A.card)) :
    D.map (enum A) ⊆ A := by
  exact (map_subset_map.mpr (subset_univ D)).trans (enum_univ A).subset

private theorem edge_lift (A : Finset (Fin n)) (e : Edge n)
    (h₁ : e.val.1 ∈ A) (h₂ : e.val.2 ∈ A) : ∃ f, edgeIn A f = e := by
  obtain ⟨x, _, hx⟩ := mem_map.mp ((enum_univ A).symm.subset h₁)
  obtain ⟨y, _, hy⟩ := mem_map.mp ((enum_univ A).symm.subset h₂)
  have hxy : x < y := by
    apply (A.orderEmbOfFin rfl).strictMono.lt_iff_lt.mp
    change enum A x < enum A y
    rw [hx, hy]
    exact e.property
  exact ⟨⟨(x, y), hxy⟩, Subtype.ext (Prod.ext hx hy)⟩

private theorem closed_map {w : Sample n K} {t : ℕ} {A : Finset (Fin n)}
    (h : isClosed (seen w t) A) (D : Finset (Fin A.card)) :
    isClosed (seen w t) (D.map (enum A)) ↔ isClosed (seen (induce w A) t) D := by
  have edge (f : Edge A.card) :
      edgeIn A f ∈ seen w t ↔ f ∈ seen (induce w A) t := by simp [seen, induce]
  have mem (f : Edge A.card) :
      ((edgeIn A f).val.1 ∈ D.map (enum A) ↔ (edgeIn A f).val.2 ∈ D.map (enum A)) ↔
      (f.val.1 ∈ D ↔ f.val.2 ∈ D) :=
    iff_congr (mem_map' (enum A)) (mem_map' (enum A))
  constructor
  · intro hD f hf
    exact (mem f).mp (hD _ ((edge f).mpr hf))
  · intro hD e he
    by_cases hx : e.val.1 ∈ A
    · obtain ⟨f, rfl⟩ := edge_lift A e hx ((h e he).mp hx)
      exact (mem f).mpr (hD f ((edge f).mp he))
    · exact iff_of_false (fun z => hx (enum_subset A D z))
        (fun z => hx ((h e he).mpr (enum_subset A D z)))

private theorem block_map {w : Sample n K} {t : ℕ} {A : Finset (Fin n)}
    (h : isClosed (seen w t) A) (D : Finset (Fin A.card)) :
    isBlock (seen w t) (D.map (enum A)) ↔ isBlock (seen (induce w A) t) D := by
  have ne (B : Finset (Fin A.card)) :
      (B.map (enum A)).Nonempty ↔ B.Nonempty := by simp [nonempty_iff_ne_empty]
  refine and_congr (ne D) (and_congr (closed_map h D) ?_)
  constructor
  · intro m B hb nb cb
    exact map_injective (enum A) (m _ (map_subset_map.mpr hb)
      ((ne B).mpr nb) ((closed_map h B).mpr cb))
  · intro m B hb nb cb
    obtain ⟨E, rfl⟩ := subset_enum (hb.trans (enum_subset A D))
    rw [m _ (map_subset_map.mp hb) ((ne E).mp nb) ((closed_map h E).mp cb)]

theorem spans_closed (S : Finset (Edge n)) :
    spans S ↔ ∀ A : Finset (Fin n), A.Nonempty → isClosed S A → A = univ := by
  constructor
  · intro hs A ha hc
    by_contra h
    obtain ⟨e, he, hxy | hyx⟩ := hs A ha h
    · exact hxy.2 ((hc e he).mp hxy.1)
    · exact hyx.2 ((hc e he).mpr hyx.1)
  · intro hm A ha hne
    by_contra hn
    apply hne (hm A ha ?_)
    intro e he
    exact ⟨fun hx => by_contra fun hy => hn ⟨e, he, .inl ⟨hx, hy⟩⟩,
      fun hy => by_contra fun hx => hn ⟨e, he, .inr ⟨hy, hx⟩⟩⟩

theorem block_induce (w : Sample n K) (t : ℕ) (A : Finset (Fin n)) (ha : A.Nonempty) :
    A ∈ blocks (seen w t) ↔ isClosed (seen w t) A ∧ spans (seen (induce w A) t) := by
  rw [mem_blocks]
  by_cases hc : isClosed (seen w t) A
  · have e := block_map hc univ
    rw [enum_univ] at e
    rw [e, and_iff_right hc, spans_closed]
    have : NeZero A.card := ⟨ne_of_gt (card_pos.mpr ha)⟩
    simp [isBlock, isClosed, univ_nonempty]
  · exact iff_of_false (fun z => hc z.2.1) (fun z => hc z.1)

theorem restrict_card {w : Sample n K} {A : Finset (Fin n)} {t : ℕ}
    (hc : isClosed (seen w t) A) :
    (blocks (seen (induce w A) t)).card =
    ((blocks (seen w t)).filter fun B => B ⊆ A).card := by
  apply card_bij (fun B _ => B.map (enum A))
  · intro B hb
    exact mem_filter.mpr ⟨mem_blocks.mpr ((block_map hc B).mpr (mem_blocks.mp hb)), enum_subset A B⟩
  · intro _ _ _ _ eq
    exact map_injective (enum A) eq
  · intro B hb
    obtain ⟨hb, hba⟩ := mem_filter.mp hb
    obtain ⟨D, rfl⟩ := subset_enum hba
    exact ⟨D, mem_blocks.mpr ((block_map hc D).mp (mem_blocks.mp hb)), rfl⟩

end RwgMst
