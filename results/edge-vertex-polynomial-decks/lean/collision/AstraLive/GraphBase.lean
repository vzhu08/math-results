import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace GraphPolynomial

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Pair (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

def Simple (A : Mat n) : Prop :=
  (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1)
def edges (A : Mat n) : Finset (Pair n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ A e.1 e.2 = 1
def del (A : Mat n) (e : Pair n) : Mat n := Matrix.of fun i j =>
  if (i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1) then 0 else A i j
def pin (A : Mat n) (e : Pair n) : Mat n := Matrix.of fun i j =>
  if i = e.1 ∨ j = e.1 ∨ i = e.2 ∨ j = e.2 then 0 else A i j
def deck (A : Mat n) (f : Mat n → Pair n → Mat n) :=
  (edges A).val.map fun e => Matrix.charpoly (f A e)
def agree (A B : Mat n) : Prop := deck A del = deck B del ∧ deck A pin = deck B pin

def ends (e : Pair n) : Finset (Fin n) := {e.1,e.2}
def within (A : Mat n) (S : Finset (Fin n)) := (edges A).filter fun e => ends e ⊆ S
def star (A : Mat n) (x : Fin n) := (edges A).filter fun e => x ∈ ends e
def nbr (A : Mat n) (S : Finset (Fin n)) (x : Fin n) := S.filter fun y => A x y = 1

/-- A cut separating two edges, with no edge crossing between its sides. -/
def Split (A : Mat n) : Prop :=
  ∃ S : Finset (Fin n), (within A S).Nonempty ∧ (within A Sᶜ).Nonempty ∧
    ∀ e ∈ edges A, ends e ⊆ S ∨ ends e ⊆ Sᶜ

/-- Principal determinant at zero, using unit diagonal entries outside S. -/
def core (A : Mat n) (S : Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then -(A i j) else if i = j then 1 else 0

def val (A : Mat n) (S : Finset (Fin n)) := (core A S).det
def score (A : Mat n) (e : Pair n) : ℕ := (star A e.1).card + (star A e.2).card
def Isolate (A : Mat n) (S : Finset (Fin n)) : Prop := ∃ x ∈ S, nbr A S x = ∅

end GraphPolynomial
