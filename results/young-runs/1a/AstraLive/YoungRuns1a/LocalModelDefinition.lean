import Mathlib.Analysis.Real.Sqrt

namespace YoungRuns1a

/-- The mass parameter for the `G` kernel, on the real radial line. -/
noncomputable def criticalParameter (t : ℝ) : ℝ :=
  1 - 3 * (t ^ 2 / (1 - t + t ^ 2))

/- The exact values of the G arithmetic certificate after the imaginary
components cancel. Identifying them with the operator expressions is a
separate calculation. -/

noncomputable def cornerOrigin : ℝ :=
  2431 / 30 - (394273 / 55125) * Real.sqrt 105

noncomputable def cornerPairing : ℝ :=
  7081486044252843053966347 / 47574161565582343387500 -
    (17029057620719039735302364 / 1248821741096536513921875) * Real.sqrt 105

noncomputable def cornerTailSq : ℝ :=
  -2413497957085192054305433900939002683335349 / 789754104996616591693567522238693376000000 +
    (4761280962510160239262196758335838383320297 / 15230972024934748554090230786031943680000000) *
      Real.sqrt 105

end YoungRuns1a
