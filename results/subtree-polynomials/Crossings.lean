module

public import Crossings.TreeRealize
public import Crossings.Deck
public import Crossings.Noniso

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph

/-- Even trees of maximum degree at most four can meet exactly k times. -/
theorem tree_exactly (k : ℕ) :
    ∃ t u : RT, Matched t u ∧ Nonempty (Fin k ≃
      {p : ℝ // 0 < p ∧ p < 1 ∧ reliability t.G p = reliability u.G p}) := by
  let r : Fin k → ℚ := fun i => ((i.val : ℚ) + 1) / ((k : ℚ) + 1)
  have pos : 0 < (k : ℚ) + 1 := by positivity
  have pos' (i : Fin k) : 0 < (r i : ℝ) ∧ (r i : ℝ) < 1 := by
    have h : 0 < r i ∧ r i < 1 := by
      refine ⟨div_pos (by positivity) pos, (div_lt_one pos).mpr ?_⟩
      exact add_lt_add_left (by exact_mod_cast i.isLt) _
    exact_mod_cast h
  have inj : Function.Injective (fun i => (r i : ℝ)) := by
    intro i j hij
    change (r i : ℝ) = (r j : ℝ) at hij
    have h : r i = r j := by exact_mod_cast hij
    unfold r at h
    exact Fin.ext (by exact_mod_cast add_right_cancel ((div_left_inj₀ pos.ne').mp h))
  obtain ⟨t, u, hm, eq⟩ := tree_prescribe r
  let f : Fin k → {p : ℝ // 0 < p ∧ p < 1 ∧ reliability t.G p = reliability u.G p} :=
    fun i => ⟨r i, (pos' i).1, (pos' i).2, (eq _ (pos' i).1 (pos' i).2).1.mpr ⟨i, rfl⟩⟩
  refine ⟨t, u, hm, ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩⟩
  · exact fun _ _ h => inj (congrArg Subtype.val h)
  · rintro ⟨p, hp, hp', hz⟩
    obtain ⟨i, hi⟩ := (eq p hp hp').1.mp hz
    exact ⟨i, Subtype.ext hi.symm⟩

/-- Exactly k distinct interior intersections, for each natural number k.
The witnesses have equal vertex counts and equal edge counts. -/
theorem exactly (k : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ H.Connected ∧ Fintype.card V = Fintype.card W ∧
      Nat.card G.edgeSet = Nat.card H.edgeSet ∧
      Nonempty (Fin k ≃ {p : ℝ // 0 < p ∧ p < 1 ∧ reliability G p = reliability H p}) := by
  obtain ⟨t, u, hm, h⟩ := tree_exactly k
  exact ⟨_, _, t.fin, u.fin, t.G, u.G, t.tree.connected, u.tree.connected, hm.1, hm.2.1, h⟩

/-- A counterexample to reconstruction from the global subtree counts
and the multiset of all vertex-rooted subtree counts. -/
theorem reconstruction_counterexample :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.IsTree ∧ H.IsTree ∧ Fintype.card V = 30 ∧ Fintype.card W = 30 ∧
      IsEmpty (G ≃g H) ∧ (∀ x : ℝ, C G x = C H x) ∧
      ∃ e : V ≃ W, ∀ v x, rooted G v x = rooted H (e v) x :=
  ⟨_, _, grouped.fin, mixed.fin, grouped.G, mixed.G, grouped.tree, mixed.tree,
    deck_size.1, deck_size.2, deck_noniso, deck_global, matchVertices, deck_local⟩

end Crossings

#print axioms Crossings.realize
#print axioms Crossings.realize_reliability
#print axioms Crossings.prescribe
#print axioms Crossings.exactly
#print axioms Crossings.subtree_realization
#print axioms Crossings.tree_reliability
#print axioms Crossings.tree_prescribe
#print axioms Crossings.tree_exactly
#print axioms Crossings.reconstruction_counterexample
