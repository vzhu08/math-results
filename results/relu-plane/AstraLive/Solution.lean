import AstraLive.Gap
import AstraLive.Coverage
import AstraLive.Hinges

namespace Plane
variable {m k c : ℕ}

/-- The map in the reduction covers the plane exactly for true quantified formulas. -/
theorem reduction (f : CNF m k c) : Function.Surjective (planeMap f) ↔ trueQ f := by
  refine ⟨fun hs => ?_, onto_of_true⟩
  by_contra hf
  obtain ⟨Y,_,_,h⟩ := gap f hf
  let t := (1/2 : ℝ)^m / 8
  have ht : 0 < t := by unfold t; positivity
  apply h t ht
  · unfold t at *
    linarith
  · exact hs (Y,t)

end Plane
