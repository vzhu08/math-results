import AstraLive.Defs
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Finset Filter Topology
namespace FibSums

def IsFib (x : ℤ) : Prop := ∃ i : ℕ, x = (Nat.fib i : ℤ)

open Classical in
def fibPart (A : Finset ℤ) := A.filter IsFib

def nonFib (A : Finset ℤ) : ℕ := A.card - (fibPart A).card

def ratio (A : Finset ℤ) : ℝ := (nonFib A : ℝ) / A.card

end FibSums
