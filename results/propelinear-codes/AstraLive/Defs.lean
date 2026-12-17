import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Group

namespace Propelinear

variable {G X : Type*} [Group G] [MulAction G X]

def support (o : X) (C : Subgroup G) : Set X :=
  {x | ∃ c ∈ C, c • o = x}

def freeAt (o : X) (C : Subgroup G) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a • o = b • o → a = b

def differences (o : X) (C D : Subgroup G) : Set G :=
  {g | g • o = o ∧ ∃ a ∈ C, ∃ b ∈ D, a⁻¹ * b = g}

/-- A constant-order family with a uniform bound on pairwise intersections. -/
def Packing (o : X) (size cap : ℕ) (F : Set (Subgroup G)) : Prop :=
  (∀ C ∈ F, freeAt o C ∧ Nat.card C = size) ∧
  ∀ C ∈ F, ∀ D ∈ F, C ≠ D → Nat.card ↥(C ⊓ D) ≤ cap

end Propelinear
