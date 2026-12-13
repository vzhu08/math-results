import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Interval.Finset.Nat

/-! Graph model for Chan–Heilman–Panova, arXiv:2604.19094v1, §6.6. -/

namespace Spine

/-- The tip is empty for the empty graph and a singleton at every later stage. -/
structure Marked where
  V : Type
  vertices : Fintype V
  graph : SimpleGraph V
  tip : Set V

attribute [instance] Marked.vertices

def start : Marked := ⟨Empty, inferInstance, ⊥, ∅⟩

/-- Add a spine vertex (none) next to the old tip, with a new leaves.
    The old graph occupies the right summand. -/
def links (G : Marked) (a : ℕ) :
    Option (Fin a ⊕ G.V) → Option (Fin a ⊕ G.V) → Prop
  | none, some (.inl _) => True
  | none, some (.inr v) => v ∈ G.tip
  | some (.inr v), some (.inr u) => G.graph.Adj v u
  | _, _ => False

def grow (a : ℕ) (G : Marked) : Marked where
  V := Option (Fin a ⊕ G.V)
  vertices := inferInstance
  graph := SimpleGraph.fromRel (links G a)
  tip := {none}

/-- All finite leaf-count words, read from the far end to the head. -/
def caterpillar (l : List ℕ) : Marked := l.foldr grow start

abbrev selections (G : Marked) := {S : Set G.V // G.graph.IsIndepSet S}

noncomputable def count (l : List ℕ) := Nat.card (selections (caterpillar l))

open Classical in
noncomputable def values (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∃ l : List ℕ, count l = m

end Spine
