import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace FibSums.Lacunary

open Finset
noncomputable section

/-- Multiplicative growth of a positive sequence. Integer sequences may be coerced. -/
def Growth (u : ℕ → ℝ) (q : ℝ) : Prop := ∀ i, 0 < u i ∧ q * u i ≤ u (i+1)

def Far (K : ℕ) (A : Finset ℕ) : Prop :=
  A.card ≤ 2 ∧ ∀ i ∈ A, ∀ j ∈ A, i < j → i+K ≤ j

abbrev Rep := Finset ℕ × Finset ℕ

def Signed (u : ℕ → ℝ) (K : ℕ) (v : ℝ) (r : Rep) : Prop :=
  Far K r.1 ∧ Far K r.2 ∧ Disjoint r.1 r.2 ∧ (∑ i ∈ r.1, u i) - (∑ i ∈ r.2, u i) = v

end
end FibSums.Lacunary
