import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset

namespace RangeTest

variable {E I : Type*} [DecidableEq E]

noncomputable def prob (p : E → ℝ) (x : Finset E) := ∏ a ∈ x, p a

noncomputable def law (U : Finset E) (p : E → ℝ) (x : Finset E) :=
  prob p x * prob (1-p) (U \ x)

noncomputable def avg (U : Finset E) (p : E → ℝ) (f : Finset E → ℝ) : ℝ :=
  ∑ x ∈ U.powerset, law U p x * f x

noncomputable def hit (A x : Finset E) : ℝ := if A ⊆ x then 1 else 0

noncomputable def mu (p : E → ℝ) (B : I → Finset E) (s : Finset I) : ℝ :=
  ∑ i ∈ s, prob p (B i)

/-- Ordered pairs, including the diagonal for all nonempty supports. -/
noncomputable def delta (p : E → ℝ) (B : I → Finset E) (s : Finset I) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s with ¬Disjoint (B i) (B j), prob p (B i ∪ B j)

end RangeTest
