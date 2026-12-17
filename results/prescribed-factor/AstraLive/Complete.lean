import AstraLive.OneHot

namespace Prescribed
open Sum
variable {V D : Type} [DecidableEq D]

/-- Use the same coloring twice to construct a witness.
    Necessity will only read one of the two palettes. -/
def twin (f : V → D) : Point V D → Point V D → ℕ
  | inl x, inr (inl d) | inr (inl d), inl x
  | inl x, inr (inr d) | inr (inr d), inl x => if f x = d then 1 else 0
  | _, _ => 0

theorem twin_simple (f : V → D) : Simple (twin f) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | (a | b)) (y | (c | d)) <;> rfl
  · rintro (x | (a | b)) <;> rfl
  · rintro (x | (a | b)) (y | (c | d)) <;> simp only [twin]
    all_goals
      first
      | exact Nat.zero_le 1
      | split
        · exact Nat.le_refl 1
        · exact Nat.zero_le 1

theorem complete_iff {V D : Type} [Fintype V] [Fintype D] [DecidableEq D]
    [Nonempty D] (R : V → V → ℕ) :
    (∃ C : Point V D → Point V D → ℕ, Simple C ∧ Product (coupled R) C complete) ↔
    Rainbow D R := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨d₀⟩ : Nonempty D := inferInstance
    have pick (v : V) : ∑ d, C (inr (inr d)) (inl v) = 1 := by
      simpa only [Point, Fintype.sum_sum_type, coupled, complete, Nat.one_mul,
        Nat.zero_mul, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
        using h (inr (inl d₀)) (inl v)
    choose f hf using fun v => oneHot _ (pick v)
    refine ⟨f, ?_⟩
    intro u d
    have he (v : V) : C (inl v) (inr (inr d)) = if f v = d then 1 else 0 := by
      rw [hC.1, hf v d]
      exact if_congr eq_comm rfl rfl
    simpa only [Point, Fintype.sum_sum_type, coupled, complete, Nat.zero_mul,
      Finset.sum_const_zero, Nat.zero_add, Nat.add_zero, he] using h (inl u) (inr (inr d))
  · rintro ⟨f, hf⟩
    refine ⟨twin f, twin_simple f, ?_⟩
    simp only [Product, Point, Sum.forall, Fintype.sum_sum_type, coupled, twin, complete,
      Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Finset.sum_const_zero, Nat.zero_add, Nat.add_zero]
    simp only [hf, Fintype.sum_ite_eq]
    simp

end Prescribed
