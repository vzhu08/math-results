import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Common imports for two independent parts of the radius argument.
The shift calculation needs a star ring. The scaling argument uses only
a real normed space, which includes a complex Hilbert space by restriction. -/
