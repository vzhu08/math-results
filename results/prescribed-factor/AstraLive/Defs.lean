import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! All matrices are over ℕ. Graphs are simple and labelled. -/
namespace Prescribed

variable {V X Y D : Type}

def Simple (A : V → V → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ ∀ i j, A i j ≤ 1

def Product [Fintype V] (B C A : V → V → ℕ) : Prop :=
  ∀ i j, ∑ k, B i k * C k j = A i j

/-- The four blocks, in order, are X, Y, W and L. Both W and L use labels D. -/
abbrev Site (X Y D : Type) := (X ⊕ Y) ⊕ (D ⊕ D)

open Sum

/-- Edges of the input bipartite graph and a separate complete bipartite graph. -/
def left (I : X → Y → ℕ) : Site X Y D → Site X Y D → ℕ
  | inl (inl x), inl (inr y) => I x y
  | inl (inr y), inl (inl x) => I x y
  | inr (inl _), inr (inr _) => 1
  | inr (inr _), inr (inl _) => 1
  | _, _ => 0

/-- The two complete bipartite components X-L and Y-W. -/
def target : Site X Y D → Site X Y D → ℕ
  | inl (inl _), inr (inr _) | inr (inr _), inl (inl _) => 1
  | inl (inr _), inr (inl _) | inr (inl _), inl (inr _) => 1
  | _, _ => 0

def Solvable [Fintype X] [Fintype Y] (D : Type) [Fintype D] (I : X → Y → ℕ) : Prop :=
  ∃ C : Site X Y D → Site X Y D → ℕ, Simple C ∧ Product (left I) C target

/-- Every vertex sees each label once on the other shore. -/
def Cover [Fintype X] [Fintype Y] (D : Type) [DecidableEq D] (I : X → Y → ℕ) : Prop :=
  ∃ f : X → D, ∃ g : Y → D,
    (∀ x d, ∑ y, I x y * (if g y = d then 1 else 0) = 1) ∧
    (∀ y d, ∑ x, I x y * (if f x = d then 1 else 0) = 1)

/-- Restriction to S distinguishes vectors with equal B-image. -/
def Determines [Fintype V] (B : V → V → ℕ) (S : Set V) : Prop :=
  ∀ f g : V → ℕ, (∀ i, ∑ k, B i k * f k = ∑ k, B i k * g k) →
    (∀ i ∈ S, f i = g i) → f = g

/-! A single complete bipartite target. The old graph can now be arbitrary. -/

abbrev Point (V D : Type) := V ⊕ (D ⊕ D)

/-- Disjoint union of R and the complete bipartite graph on two palettes. -/
def coupled (R : V → V → ℕ) : Point V D → Point V D → ℕ
  | inl u, inl v => R u v
  | inr (inl _), inr (inr _) | inr (inr _), inr (inl _) => 1
  | _, _ => 0

/-- Single biclique with the old vertices on one side, both palettes on the other. -/
def complete : Point V D → Point V D → ℕ
  | inl _, inr _ | inr _, inl _ => 1
  | _, _ => 0

def Rainbow [Fintype V] (D : Type) [DecidableEq D] (R : V → V → ℕ) : Prop :=
  ∃ f : V → D, ∀ u d, ∑ v, R u v * (if f v = d then 1 else 0) = 1

end Prescribed
