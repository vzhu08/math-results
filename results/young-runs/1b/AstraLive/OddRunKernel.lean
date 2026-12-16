import Mathlib.RingTheory.PowerSeries.Inverse

namespace YoungRuns

/-- The allowed lengths in H are precisely the positive odd integers. -/
noncomputable def allowedOddRuns (K : Type*) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => if n % 2 = 1 then 1 else 0

/-- Formal counterpart of the rational symbol for one direction. -/
noncomputable def signedOddRuns (K : Type*) [Field K] : PowerSeries K :=
  PowerSeries.X * (1 + PowerSeries.X - PowerSeries.X ^ 2)⁻¹

end YoungRuns
