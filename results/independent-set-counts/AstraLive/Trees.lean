import AstraLive.Restricted
import AstraLive.TreeModel

/-! Each nonempty spine gives a tree in Mathlib's sense. There is a path
to the tip from every vertex. Assign each edge to its endpoint farther
from the tip, so the number of edges is at most the number of non-tips. -/

open SimpleGraph Finset
namespace Spine

private def reaches (G : Marked) :=
  ∀ x, ∃ r ∈ G.tip, G.graph.Reachable r x

private def covers (G : Marked) (f : G.V → G.V) :=
  ∀ ⦃x y⦄, G.graph.Adj x y →
    (x ∉ G.tip ∧ f x = y) ∨ (y ∉ G.tip ∧ f y = x)

private def liftOld (G : Marked) (a : ℕ) : G.graph →g (grow a G).graph where
  toFun x := some (Sum.inr x)
  map_rel' := by
    intro x y h
    exact ⟨fun eq ↦ h.ne (by simpa using eq), Or.inl h⟩

private theorem reaches_grow (G : Marked) (a : ℕ) (h : reaches G) : reaches (grow a G) := by
  rintro (_ | (i | x))
  · exact ⟨none, rfl, Reachable.refl _⟩
  · exact ⟨none, rfl, Adj.reachable ⟨by simp, Or.inl trivial⟩⟩
  · obtain ⟨r, hr, hx⟩ := h x
    have he : (grow a G).graph.Adj none ((liftOld G a) r) :=
      ⟨by change (none : Option (Fin a ⊕ G.V)) ≠ some (Sum.inr r); simp, Or.inl hr⟩
    exact ⟨none, rfl, he.reachable.trans (hx.map (liftOld G a))⟩

open Classical in
private noncomputable def parent (G : Marked) (a : ℕ) (f : G.V → G.V) :
    (grow a G).V → (grow a G).V
  | none => none
  | some (.inl _) => none
  | some (.inr x) => if x ∈ G.tip then none else some (.inr (f x))

private theorem covers_grow (G : Marked) (a : ℕ) {f : G.V → G.V} (hf : covers G f) :
    covers (grow a G) (parent G a f) := by
  have off : ∀ z : Fin a ⊕ G.V, some z ∉ (grow a G).tip := by
    intro z
    change some z ≠ none
    simp
  have aux : ∀ x y, links G a x y →
      (x ∉ (grow a G).tip ∧ parent G a f x = y) ∨
      (y ∉ (grow a G).tip ∧ parent G a f y = x) := by
    rintro (_ | (i | x)) (_ | (j | y)) h
    all_goals simp only [links] at h
    · exact Or.inr ⟨off _, rfl⟩
    · exact Or.inr ⟨off _, by simp [parent, h]; rfl⟩
    · rcases hf h with ⟨hn, he⟩ | ⟨hn, he⟩
      · exact Or.inl ⟨off _, by simp [parent, hn, he]; rfl⟩
      · exact Or.inr ⟨off _, by simp [parent, hn, he]; rfl⟩
  rintro x y ⟨_, h | h⟩
  · exact aux x y h
  · exact (aux y x h).symm

private theorem pointers (l : List ℕ) :
    reaches (caterpillar l) ∧ ∃ f, covers (caterpillar l) f := by
  induction l with
  | nil =>
    exact ⟨fun x ↦ Empty.elim x, id, fun x ↦ Empty.elim x⟩
  | cons a l ih =>
    obtain ⟨h, f, hf⟩ := ih
    exact ⟨reaches_grow _ a h, parent _ a f, covers_grow _ a hf⟩

private theorem size (G : Marked) {r : G.V} (hr : r ∈ G.tip)
    {f : G.V → G.V} (h : covers G f) :
    Nat.card G.graph.edgeSet + 1 ≤ Nat.card G.V := by
  let U := (Set.univ : Set G.V) \ {r}
  have hs : G.graph.edgeSet ⊆ (fun x ↦ s(x, f x)) '' U := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      rcases h ((G.graph.mem_edgeSet).mp he) with ⟨hn, heq⟩ | ⟨hn, heq⟩
      · exact ⟨x, ⟨trivial, fun eq ↦ hn ((show x = r from eq).symm ▸ hr)⟩,
          by simp [heq]⟩
      · refine ⟨y, ⟨trivial, fun eq ↦ hn ?_⟩, ?_⟩
        · exact (show y = r from eq).symm ▸ hr
        · simp [heq]
  have hu := (Set.ncard_le_ncard hs).trans (Set.ncard_image_le)
  calc
    _ ≤ U.ncard + 1 := Nat.add_le_add_right hu _
    _ = _ := (Set.ncard_sdiff_singleton_add_one (Set.mem_univ r)).trans (Set.ncard_univ _)

theorem isTree_of_nonempty {l : List ℕ} (hl : l ≠ []) : (caterpillar l).graph.IsTree := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a l =>
    let G := caterpillar (a :: l)
    obtain ⟨h, f, hf⟩ := pointers (a :: l)
    have hall : ∀ x, G.graph.Reachable none x := by
      intro x
      obtain ⟨r, hr, hx⟩ := h x
      have eq : r = none := hr
      exact eq ▸ hx
    have hc : G.graph.Connected :=
      (connected_iff _).mpr ⟨fun x y ↦ (hall x).symm.trans (hall y), ⟨none⟩⟩
    exact isTree_iff_connected_and_card.mpr
      ⟨hc, le_antisymm (size G (r := none) rfl hf) hc.card_vert_le_card_edgeSet_add_one⟩

theorem restricted_subset_trees (N : ℕ) : restricted N ⊆ treeValues N := by
  classical
  intro m hm
  obtain ⟨hi, l, hl, he⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hi, (caterpillar l).V, (caterpillar l).vertices,
    (caterpillar l).graph, isTree_of_nonempty hl.1, he⟩

end Spine
