import AstraLive.Model
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Spine

open Classical in
/-- The distinct independent-set counts through N from arbitrary finite,
nonempty, connected, acyclic simple graphs. -/
noncomputable def treeValues (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m =>
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsTree ∧ Nat.card {S : Set V // G.IsIndepSet S} = m

end Spine
