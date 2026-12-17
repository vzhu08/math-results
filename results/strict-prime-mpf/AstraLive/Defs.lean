import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Matrix.Mul

namespace StrictMPF

/-- An involutive graph automorphism moving every vertex. -/
def HasFlip {I : Type} (E : I → I → Prop) : Prop :=
  ∃ f : I → I, Function.Involutive f ∧ (∀ i, f i ≠ i) ∧ ∀ i j, E (f i) (f j) ↔ E i j

def Simple {V : Type} (M : Matrix V V ℕ) : Prop :=
  (∀ x y, M x y = M y x) ∧ (∀ x y, M x y ≤ 1) ∧ ∀ x, M x x = 0

/-- Conditions that turn a block matrix into an adjacency matrix by permuting rows. -/
def Compatible {V : Type} (σ : V → V) (M : Matrix V V ℕ) : Prop :=
  (∀ x y, M x y = M y x) ∧ (∀ x y, M x y ≤ 1) ∧ (∀ x, M (σ x) x = 0) ∧
    ∀ x y, M (σ x) (σ y) = M x y

def twist {V : Type} (σ : V → V) (M : Matrix V V ℕ) : Matrix V V ℕ :=
  Matrix.of fun x y => M (σ x) y

end StrictMPF
