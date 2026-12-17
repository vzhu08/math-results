import AstraLive.Incidence
import Mathlib.Data.Nat.Sqrt

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

abbrev Values := Finset ℝ
abbrev Edges := Finset (ℝ × ℝ)

def plus (S B : Values) := (S ×ˢ B).image fun t => t.1 + t.2
def diff (S B : Values) := (S ×ˢ B).image fun t => t.1 - t.2
def both (S B : Values) := diff S B ∩ diff B S
def repeated (S B : Values) := (B ×ˢ B).filter fun x => x.1 ≠ x.2 ∧ x.1 + x.2 ∈ plus S S
def cost (r : ℕ) := r * (Nat.sqrt r + 1)

def shift (z : ℝ → ℝ) (x : ℝ) := x - z x
def parallel (B : Values) (z : ℝ → ℝ) :=
  (B ×ˢ B).filter fun x => shift z x.1 = shift z x.2
def opposite (B : Values) (z : ℝ → ℝ) :=
  (B ×ˢ B).filter fun x => shift z x.1 = -shift z x.2

end
end FibSums.Charge
