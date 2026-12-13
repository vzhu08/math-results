import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AnchorTree

open scoped BigOperators

variable {I : Type*}

noncomputable def v (S : Finset I) : ℝ := (S.card : ℝ)

noncomputable def h (w : I → I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, w i j

variable [Fintype I]

noncomputable def r (x : ℝ) (w : I → I → ℝ) (b : I → ℝ) (i : I) : ℝ :=
  x + b i - ∑ j, w j i * b j

end AnchorTree