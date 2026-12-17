import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

noncomputable section
open Finset

namespace FamilyPacking

structure Family (F : Set (Finset ℕ)) : Prop where
  single : ∀ i, {i} ∈ F
  lower : ∀ {s t}, s ∈ F → t ⊆ s → t ∈ F

def Large (F : Set (Finset ℕ)) : Prop :=
  ∀ M : Set ℕ, M.Infinite → ∀ k : ℕ,
    ∃ s ∈ F, (∀ i ∈ s, i ∈ M) ∧ s.card = k

def Good (F : Set (Finset ℕ)) (w : ℕ → ℝ) : Prop :=
  w ∈ Set.Icc (0 : ℕ → ℝ) 1 ∧ ∀ s ∈ F, ∑ i ∈ s, w i ≤ 1

def cost (E : ℕ → Finset ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (1 - ∑ i ∈ E j, w i)

def Blocks (F : Set (Finset ℕ)) (B : Set ℕ) (E : ℕ → Finset ℕ) : Prop :=
  (∀ j, E j ∈ F ∧ (E j).Nonempty ∧ ∀ i ∈ E j, i ∈ B ∧ j ≤ i) ∧
  ∀ j, ∀ a ∈ E j, ∀ b ∈ E (j+1), a < b

/-- Only coordinates and admissible subsets of the finite union occur here. -/
def Fits (F : Set (Finset ℕ)) (E : ℕ → Finset ℕ) (k : ℕ) : Prop :=
  let U := (range k).biUnion E
  ∃ w : ℕ → ℝ, (∀ i ∈ U, w i ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ s ∈ F, s ⊆ U → ∑ i ∈ s, w i ≤ 1) ∧ cost E w k ≤ 1/2

def Packing (F : Set (Finset ℕ)) (B : Set ℕ) : Prop :=
  ∃ E, Blocks F B E ∧ ∀ k, Fits F E k

def Saturates (F : Set (Finset ℕ)) (B : Set ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (r : ℝ), r < 1 →
    ∃ s ∈ F, (∀ i ∈ s, i ∈ B ∧ N ≤ i) ∧ r < ∑ i ∈ s, w i

variable {𝕜 : Type} [RCLike 𝕜]

def Caps (F : Set (Finset ℕ)) (p : ℝ) (x : ℕ → 𝕜) (C : ℝ) : Prop :=
  ∀ s ∈ F, ∑ i ∈ s, ‖x i‖ ^ p ≤ C

/-- Unit ball and distance at least one, tested by finite p-th power sums.
The competitor zero forces both the norm and the distance to equal one. -/
def Attains (K : Type) [RCLike K] (F : Set (Finset ℕ)) (B : Set ℕ) (p q : ℝ) : Prop :=
  ∃ x : ℕ → K, Caps F p x 1 ∧
    ∀ y : ℕ → K, (∃ C, Caps F p y C) →
      Summable (B.indicator fun i => ‖y i‖ ^ q) →
      ∀ r : ℝ, r < 1 → ∃ s ∈ F, r < ∑ i ∈ s, ‖x i - y i‖ ^ p

def spare (F : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {s | s ∈ F ∨ ∃ a ∈ s, s.erase a ∈ F}

end FamilyPacking
