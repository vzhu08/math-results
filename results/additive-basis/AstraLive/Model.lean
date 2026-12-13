-- Lean 4.36.0
-- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace MixedPlane

variable {α : Type*}

def label {p : ℕ} (C : ℤ → α) (t : ZMod p) : α × ℕ × ℕ :=
  (C (t.val : ℤ), t.val % 2, 100 * t.val / p)

def SymmetricObstruction (p a b : ℕ) (C : ℤ → α) : Prop :=
  ∀ u u' v v' : ℤ,
    (0 ≤ u ∧ u < (p : ℤ)) →
    (0 ≤ u' ∧ u' < (p : ℤ)) →
    (0 ≤ v ∧ v < (p : ℤ)) →
    (0 ≤ v' ∧ v' < (p : ℤ)) →
    u + u' = v + v' →
    (b : ℤ) * (u - u') = -(a : ℤ) * (v - v') →
    C u = C u' → C v = C v' → u = u'

end MixedPlane
