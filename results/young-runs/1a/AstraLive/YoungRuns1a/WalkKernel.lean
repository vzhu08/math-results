import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace YoungRuns1a
noncomputable section

variable {R : Type*} [Ring R]

def runDen (T : R) := 1 - T + T * T

def runWeight (T : R) := Ring.inverse (runDen T) * (T * T)

def walkKernel (S : Fin 3 → R) := 1 - ∑ i, runWeight (S i)

end
end YoungRuns1a
