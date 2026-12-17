import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

open Finset
namespace FibSums

def sums (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 + p.2

def diffs (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 - p.2

def core : Finset ℤ := {-4, -2, -1, 3, 7, 8, 10}

def f (i : ℕ) : ℤ := Nat.fib (i + 12)

def ends (n : ℕ) : Finset ℕ := {0, 1, n - 2, n - 1}

def fringe (n : ℕ) : Finset ℤ :=
  (ends n ×ˢ ({2, 3} : Finset ℤ)).image fun p => f p.1 - p.2

def block (n : ℕ) : Finset ℤ := (range n).image f ∪ fringe n

def base (n : ℕ) : Finset ℤ :=
  core ∪ (block n ∪ (block n).image (fun x => 6 - x))

def exampleSet (n : ℕ) : Finset ℤ := insert 0 (base n)

end FibSums
