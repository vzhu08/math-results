module

public import Crossings.Context
public import Crossings.DeckPair

@[expose] public section
noncomputable section
namespace Crossings
open RT

theorem seed_eq (x : ℝ) : seedA.R x = seedB.R x := twins_root 0 0 x

/-- Keep both centers and exchange the two inner branch positions. -/
def shuffle (A B : Type) :
    (((Unit ⊕ A) ⊕ A) ⊕ ((Unit ⊕ B) ⊕ B)) ≃
    (((Unit ⊕ A) ⊕ B) ⊕ ((Unit ⊕ A) ⊕ B)) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr a) => .inr (.inl (.inr a))
    | .inr (.inl (.inl b)) => .inr (.inl (.inl b))
    | .inr (.inl (.inr b)) => .inl (.inr b)
    | .inr (.inr b) => .inr (.inr b)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl (.inr b))
    | .inr (.inl (.inl b)) => .inr (.inl (.inl b))
    | .inr (.inl (.inr a)) => .inl (.inr a)
    | .inr (.inr b) => .inr (.inr b)
  left_inv := by rintro ((a | a) | ((b | b) | b)) <;> rfl
  right_inv := by rintro ((a | a) | ((b | b) | b)) <;> rfl

def matchVertices : grouped.V ≃ mixed.V := shuffle seedA.V seedB.V

theorem deck_size : grouped.size = 30 ∧ mixed.size = 30 := by
  simp [grouped, mixed, fork2, seedA, seedB, leftTree, rightTree]

theorem deck_global (x : ℝ) : C grouped.G x = C mixed.G x := by
  change grouped.U x = mixed.U x
  simp only [grouped, mixed, fork2, U_link, R_link, R_leaf, seed_eq]
  ring

/-- The same matching works for every evaluation point. -/
theorem deck_local (v : grouped.V) (x : ℝ) :
    rooted grouped.G v x = rooted mixed.G (matchVertices v) x := by
  rw [← local_zero grouped, ← local_zero mixed]
  change localAt grouped x 0 v = localAt mixed x 0 (shuffle seedA.V seedB.V v)
  generalize hv : (v : (((Unit ⊕ seedA.V) ⊕ seedA.V) ⊕ ((Unit ⊕ seedB.V) ⊕ seedB.V))) = w
  rcases w with (((⟨⟩ | a) | a) | ((⟨⟩ | b) | b)) <;>
    simp only [grouped, mixed, fork2, shuffle, Equiv.coe_fn_mk]
  all_goals
    repeat first | erw [local_left] | erw [local_right] | erw [local_leaf]
    simp only [R_link, R_leaf, seed_eq]
  all_goals ring_nf

end Crossings
