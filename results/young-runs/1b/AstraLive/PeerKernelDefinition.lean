import Mathlib.Basic.Complex.Basic

namespace YoungRuns1a

/-- The rational shift weight for runs of length at least two. -/
noncomputable def runKernel (z : ℂ) : ℂ := z ^ 2 / (1 - z + z ^ 2)

end YoungRuns1a
