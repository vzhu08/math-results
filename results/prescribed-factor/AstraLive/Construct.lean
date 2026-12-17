import AstraLive.Defs

namespace Prescribed

open Sum
variable {X Y D : Type} [DecidableEq D]

/-- Join each old vertex only to the new vertex of its own color. -/
def right (f : X → D) (g : Y → D) : Site X Y D → Site X Y D → ℕ
  | inl (inl x), inr (inl d) | inr (inl d), inl (inl x) => if f x = d then 1 else 0
  | inl (inr y), inr (inr d) | inr (inr d), inl (inr y) => if g y = d then 1 else 0
  | _, _ => 0

theorem right_simple (f : X → D) (g : Y → D) : Simple (right f g) := by
  simp [Simple, Site, Sum.forall, right]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals intros; split <;> decide

variable [Fintype X] [Fintype Y] [Fintype D]

theorem construct {I : X → Y → ℕ} (h : Cover D I) : Solvable D I := by
  obtain ⟨f, g, hy, hx⟩ := h
  refine ⟨right f g, right_simple f g, ?_⟩
  simp only [Product, Site, Sum.forall, Fintype.sum_sum_type, left, right, target,
    Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
  simp only [hy, hx, Fintype.sum_ite_eq]
  simp

end Prescribed
