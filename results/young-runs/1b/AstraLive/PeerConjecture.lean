import AstraLive.PeerDefinitions
import AstraLive.PeerEuler
import Mathlib.Basic.Complex.Basic

namespace YoungRuns1a

/-- Conjecture 1a for the actual tableau counts, with eventual recurrences
and complex polynomial coefficients. -/
def Conjecture1a : Prop :=
  ¬ EventuallyPRecursive (fun n => (G n : ℂ))

noncomputable def tableauSeries : PowerSeries ℂ :=
  PowerSeries.mk (spreadThree (fun n => (G n : ℂ)))

end YoungRuns1a
