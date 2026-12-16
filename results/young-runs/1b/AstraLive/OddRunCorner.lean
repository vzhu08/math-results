import Mathlib.Analysis.Real.Sqrt

namespace YoungRuns

/-- Algebraic value printed for the H origin by the corner jet calculation. -/
noncomputable def cornerOriginH : ℝ :=
  -1453 * Real.sqrt 10 / 675 - 20467 * Real.sqrt 5 / 6750 + 2207 / 270 +
    266 * Real.sqrt 2 / 45

/-- Algebraic value printed for the H pairing by the corner jet calculation. -/
noncomputable def cornerPairingH : ℝ :=
  691530396997 / 40040325000 - 271027196539 * Real.sqrt 10 / 50050406250

/-- Algebraic value printed for the squared H tail norm by the corner jet calculation. -/
noncomputable def cornerTailSqH : ℝ :=
  -747509641811842553 * Real.sqrt 10 / 32886720535500000 -
    34819408217 * Real.sqrt 2 / 5904900000 + 44049022921 * Real.sqrt 5 / 11809800000 +
    378256658868744163 / 5261875285680000

end YoungRuns
