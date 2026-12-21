import AstraLive.PalmModel

noncomputable section
open Finset Real
namespace Colour
variable {I : Type} [DecidableEq I] [Fintype I]

def binary (S : Finset I) (i : I) : ℕ := if i ∈ S then 1 else 0

def pmass (q : I → ℝ) (n : I → ℕ) :=
  exp (-(∑ i, q i)) * ∏ i, (q i ^ n i / ((n i).factorial : ℝ))

open scoped Classical in
def poisson (q : I → ℝ) (A : Set (I → ℕ)) :=
  ∑' n, if n ∈ A then pmass q n else 0

open scoped Classical in
def event {Ω : Type} [Fintype Ω] (X : Ω → Finset I) (A : Set (I → ℕ)) :=
  avg fun x => if binary (X x) ∈ A then (1:ℝ) else 0

end Colour
end
