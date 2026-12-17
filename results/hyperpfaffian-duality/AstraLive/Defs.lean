import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Complementary

/-- Family indices in each symbol's type, in increasing order. -/
def types : List (List ℕ) :=
  [[1,2,3,4], [1,2,3,4], [1,2,3,4], [2,3,4,8],
   [1,2,4,5], [3,4,5,8], [1,4,6,8], [1,2,5,6],
   [2,4,6,7], [1,3,7,8], [1,3,5,7], [3,5,6,7],
   [2,6,7,8], [5,6,7,8], [5,6,7,8], [5,6,7,8]]

def families : List ℕ := List.range' 1 8

def dual : List (List ℕ) := types.map fun t => families.filter (fun s => !t.contains s)

def row (ts : List (List ℕ)) (s : ℕ) : List ℕ :=
  ((ts.zipIdx 1).filter fun p => p.1.contains s).map Prod.snd

def valid (ts : List (List ℕ)) : Bool :=
  ts.length == 16 &&
    (ts.all fun t => t.length == 4 && t == families.filter t.contains) &&
    families.all fun s => (row ts s).length == 8

def inversions : List ℕ → ℕ
  | [] => 0
  | a :: l => (l.filter (· < a)).length + inversions l

def laplace (ts : List (List ℕ)) : ℕ :=
  (families.map fun s => (((row ts s).zipIdx 1).map fun p => p.1 - p.2).sum).sum

/-- Transition sign for two orderings of the same finite set. -/
noncomputable def orient {α : Type} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) : ℤˣ :=
  Equiv.Perm.sign (p⁻¹ * q)

end Complementary
