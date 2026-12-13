module

public import Crossings.Sum
public import Mathlib.Data.Finset.Sum

@[expose] public section
namespace Crossings
open SimpleGraph
variable {V W : Type}

/-- Link the two marked vertices by a single edge, keeping the left root. -/
def bridge (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ edge (Sum.inl v) (Sum.inr w)

end Crossings
