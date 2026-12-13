module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Star
variable {F : Type} [Field F] {t : ℕ}

abbrev Vertex (F : Type) [Field F] (t : ℕ) := (Fˣ × F) ⊕ Fin t

/-- The last t vertices are adjacent to their respective rows. -/
def Red (row : Fin t ↪ Fˣ) : Vertex F t → Vertex F t → Prop
  | .inl (x,y), .inl (u,v) => (x : F) * u = y + v
  | .inl (x,_), .inr i => row i = x
  | .inr i, .inl (x,_) => row i = x
  | .inr _, .inr _ => False

variable (row : Fin t ↪ Fˣ)

theorem symmetric (a b : Vertex F t) (h : Red row a b) : Red row b a := by
  rcases a with ⟨x,y⟩ | i <;> rcases b with ⟨u,v⟩ | j <;> simp only [Red] at *
  · rwa [mul_comm, add_comm]
  all_goals exact h

theorem loopless [CharP F 2] (a : Vertex F t) : ¬Red row a a := by
  rcases a with ⟨x,y⟩ | i <;> simp only [Red, not_false_eq_true]
  have hc : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul, hc, zero_mul]
  exact mul_ne_zero x.ne_zero x.ne_zero

private theorem unique_row {x u : Fˣ} {y v : F} (h : (x,y) ≠ (u,v))
    {z : Fˣ} {w : F} (a : (x : F) * z = y + w) (b : (u : F) * z = v + w) :
    (x : F) - u ≠ 0 := by
  intro e
  have e' : x = u := Units.ext (sub_eq_zero.mp e)
  subst u
  exact h (Prod.ext rfl (add_right_cancel (a.symm.trans b)))

theorem unique_common {a b c d : Vertex F t} (h : a ≠ b)
    (p : Red row a c) (q : Red row b c) (r : Red row a d) (s : Red row b d) : c = d := by
  rcases a with ⟨x,y⟩ | i <;> rcases b with ⟨u,v⟩ | j <;>
    rcases c with ⟨z,w⟩ | k <;> rcases d with ⟨l,f⟩ | m <;>
    simp only [Red, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at *
  all_goals try contradiction
  · have e : ((x : F) - u) * z = ((x : F) - u) * l := by
      linear_combination p - q - r + s
    have he : z = l := Units.ext (mul_left_cancel₀ (unique_row h p q) e)
    subst l
    exact Prod.ext rfl (add_left_cancel (p.symm.trans r))
  · exact False.elim (unique_row h p q (sub_eq_zero.mpr (by rw [← r, ← s])))
  · exact False.elim (unique_row h r s (sub_eq_zero.mpr (by rw [← p, ← q])))
  · exact row.injective (p.trans r.symm)
  · have e := q.symm.trans s
    cases e
    exact Prod.ext rfl (add_left_cancel (p.symm.trans r))
  · have e := p.symm.trans r
    cases e
    exact Prod.ext rfl (add_left_cancel (q.symm.trans s))
  · exact False.elim (h (row.injective (p.trans q.symm)))

theorem neighbors (a : Vertex F t) : ∃ g : Fˣ ↪ Vertex F t, ∀ x, Red row a (g x) := by
  rcases a with ⟨x,y⟩ | i
  · refine ⟨⟨fun z => Sum.inl (z, (x : F) * z - y), ?_⟩, ?_⟩
    · intro z w e
      exact congrArg Prod.fst (Sum.inl.inj e)
    · intro z
      change (x : F) * z = y + ((x : F) * z - y)
      abel
  · refine ⟨⟨fun z => Sum.inl (row i, (z : F)), ?_⟩, fun _ => rfl⟩
    intro z w e
    exact Units.ext (congrArg Prod.snd (Sum.inl.inj e))

variable [Fintype F] [DecidableEq F]

theorem order : Fintype.card (Vertex F t) =
    (Fintype.card F - 1) * Fintype.card F + t := by
  simp [Vertex, Fintype.card_units]

/-- No blue star with (q-1)^2+t leaves in the complement. -/
theorem no_star [CharP F 2] (a : Vertex F t) {n : ℕ}
    (f : Fin n ↪ Vertex F t) (off : ∀ i, f i ≠ a)
    (blue : ∀ i, ¬Red row a (f i)) : n < (Fintype.card F - 1)^2 + t := by
  obtain ⟨g, hg⟩ := neighbors row a
  let h : Option (Fˣ ⊕ Fin n) → Vertex F t
    | none => a
    | some (.inl u) => g u
    | some (.inr i) => f i
  have red_ne (u : Fˣ) : g u ≠ a := fun e => loopless row a (e ▸ hg u)
  have disj (u : Fˣ) (i : Fin n) : g u ≠ f i := fun e => blue i (e ▸ hg u)
  have hi : Function.Injective h := by
    rintro (_ | (u | i)) (_ | (v | j)) e <;> simp only [h] at e
    · rfl
    · exact False.elim (red_ne v e.symm)
    · exact False.elim (off j e.symm)
    · exact False.elim (red_ne u e)
    · rw [g.injective e]
    · exact False.elim (disj u j e)
    · exact False.elim (off i e)
    · exact False.elim (disj v i e.symm)
    · rw [f.injective e]
  have card := Fintype.card_le_of_injective h hi
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, order,
    Fintype.card_units] at card
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have eq : (Fintype.card F - 1) * Fintype.card F =
      (Fintype.card F - 1)^2 + (Fintype.card F - 1) := by
    conv => lhs; rhs; rw [← Nat.sub_add_cancel hq]
    ring
  omega

end Star
