import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse

namespace BarNatan
noncomputable section
abbrev R := MvPowerSeries Bool ℚ
abbrev cc : R →+* ℚ := MvPowerSeries.constantCoeff
def E (z : R) : R :=
  PowerSeries.subst z (PowerSeries.mk fun n => (Nat.factorial (n+1) : ℚ)⁻¹)
def e (z : R) : R := 1 + z * E z
end
end BarNatan
