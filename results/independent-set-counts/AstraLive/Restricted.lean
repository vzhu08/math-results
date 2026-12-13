import AstraLive.Model

namespace Spine

/-- Nonempty spines with at most four additional leaves at each vertex. -/
def small (l : List ℕ) : Prop := l ≠ [] ∧ ∀ a ∈ l, a ≤ 4

open Classical in
noncomputable def restricted (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m => ∃ l : List ℕ, small l ∧ count l = m

end Spine
