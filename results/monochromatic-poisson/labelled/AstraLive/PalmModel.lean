import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

open Finset Real
noncomputable section
namespace Colour
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

def avg (f : Ω → ℝ) := (∑ x, f x) / Fintype.card Ω

/-- The mass on simple configurations of the independent Poisson vector. -/
def pois (S : Finset I) (q : I → ℝ) (F : Finset I → ℝ) :=
  exp (-(∑ i ∈ S, q i)) * ∑ T ∈ S.powerset, (∏ i ∈ T, q i) * F T

def discrepancy (X : Ω → Finset I) (force : I → Ω → Ω) (q : I → ℝ) (i j : I) :=
  if i = j then 0 else q i * avg (fun x =>
    if (j ∈ X x ↔ j ∈ X (force i x)) then 0 else 1)

def Palm (X : Ω → Finset I) (force : I → Ω → Ω) (q : I → ℝ) :=
  ∀ i, ∀ F : Ω → ℝ, avg (fun x => if i ∈ X x then F x else 0) =
    q i * avg (fun x => F (force i x))

end Colour
end
