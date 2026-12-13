module

public import Crossings.Inflections.Classification
public import Crossings.Inflections.Tree

@[expose] public section

/-!
# The inflection conjecture for node reliability is false

Brown and Mol, *The shape of node reliability*, arXiv:1703.10573v1, p. 13,
immediately after Theorem 3.2. The theorem there gives a lower bound of one.
The conjectured uniqueness fails even for a star with one edge subdivided.

The vertex set has m ordinary leaves, a center and two more vertices on a path
from the center. The threshold m = 30 is specific to these trees.
-/

namespace NodeReliability

theorem reliability_eq_curve (m : ℕ) : reliability (tree m) = curve m :=
  funext (tree_formula m)

/-- In the specified family, orders 4 through 32 have one inflection. -/
theorem tree_one (m : ℕ) (hm : 1 ≤ m) (hu : m ≤ 29) :
    ∃! t, Inflection (reliability (tree m)) t := by
  rw [reliability_eq_curve]
  exact curve_one m hm hu

/-- All orders at least 33 in this family have exactly three inflections. -/
theorem tree_three (m : ℕ) (hm : 30 ≤ m) :
    ExactlyThree (reliability (tree m)) := by
  rw [reliability_eq_curve]
  exact curve_three m hm

/-- The concrete tree on 33 vertices. -/
theorem counterexample :
    Fintype.card (V 30) = 33 ∧ (tree 30).IsTree ∧ ExactlyThree (reliability (tree 30)) :=
  ⟨card_V 30, tree_isTree 30, tree_three 30 le_rfl⟩

/-- Negation of the tree uniqueness conjecture, with the original quantifiers. -/
theorem brown_mol_false :
    ¬ ∀ (α : Type) [Fintype α] (G : SimpleGraph α), G.IsTree → 4 ≤ Fintype.card α →
      ∃! t, Inflection (reliability G) t := by
  intro h
  obtain ⟨size, ht, x, y, z, hxy, _, hs⟩ := counterexample
  have hu := h (V 30) (tree 30) ht (by rw [size]; decide)
  exact hxy.ne (hu.unique ((hs x).mpr (.inl rfl)) ((hs y).mpr (.inr (.inl rfl))))

#print axioms tree_one
#print axioms tree_three
#print axioms counterexample
#print axioms brown_mol_false

end NodeReliability
