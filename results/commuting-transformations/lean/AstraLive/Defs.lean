import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

def xi (n : ℕ) := (range (n+1)).sup fun r => r ^ (n-r)

def bound (n : ℕ) := if n ≤ 6 then 2^(n-1) else 1 + xi n

variable {X : Type} [Fintype X] [DecidableEq X]

def Comm (M : Finset (X → X)) : Prop :=
  ∀ f ∈ M, ∀ g ∈ M, f ∘ g = g ∘ f

def Closed (M : Finset (X → X)) : Prop :=
  ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M

def Star (M : Finset (X → X)) (z : X) : Prop :=
  ∀ f, f ∈ M ↔ ∀ x, f x = x ∨ f x = z

def NullFamily (M : Finset (X → X)) (R : Finset X) (z : X) : Prop :=
  ∀ f, f ∈ M ↔ f = id ∨ ((∀ x, f x ∈ R) ∧ ∀ x ∈ R, f x = z)

def Shape (M : Finset (X → X)) : Prop :=
  if Fintype.card X ≤ 6 then
    (∃ z, Star M z) ∨ (Fintype.card X = 2 ∧ ∀ f, f ∈ M ↔ Function.Bijective f)
  else
    ∃ R : Finset X, ∃ z ∈ R, R.card ^ (Fintype.card X - R.card) = xi (Fintype.card X) ∧
      NullFamily M R z

def units (M : Finset (X → X)) := M.filter Function.Bijective

def Conclusion (M : Finset (X → X)) : Prop :=
  M.card ≤ bound (Fintype.card X) ∧ (M.card = bound (Fintype.card X) → Shape M)

def Claim (Y : Type) [Fintype Y] [DecidableEq Y] : Prop :=
  ∀ M : Finset (Y → Y), Comm M → Conclusion M

def ProductBound : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
    bound k * bound l ≤ bound (k+l-1) ∧
    (7 ≤ k+l-1 → bound k * bound l < bound (k+l-1))

structure Arithmetic (n : ℕ) : Prop where
  pow_le : ∀ k r, r ≤ k → r^(k-r) ≤ xi k
  shifted : xi (n-1) + 2^(n-2) < bound n
  null_le : 1 + xi n ≤ bound n
  null_lt : n ≤ 6 → 1 + xi n < bound n
  gap : ∀ r, r ≤ n → r^(n-r) = xi n → 7 ≤ n → 2 ≤ n-r

end CommutingTransformations
