import AstraLive.OneHot

namespace Prescribed

open Sum
variable {X Y D : Type} [DecidableEq D] [Fintype X] [Fintype Y] [Fintype D]

/-- The two entries indexed by a label and an old vertex force a unique choice.
    Reading the reverse blocks with symmetry gives all neighborhood equations. -/
theorem extract [Nonempty D] {I : X → Y → ℕ} (h : Solvable D I) : Cover D I := by
  obtain ⟨C, hC, prod⟩ := h
  obtain ⟨d₀⟩ : Nonempty D := inferInstance
  have pickX (x : X) : ∑ d, C (inr (inl d)) (inl (inl x)) = 1 := by
    simpa only [Site, Fintype.sum_sum_type, left, target, Nat.one_mul, Nat.zero_mul,
      Finset.sum_const_zero, Nat.zero_add, Nat.add_zero] using prod (inr (inr d₀)) (inl (inl x))
  have pickY (y : Y) : ∑ d, C (inr (inr d)) (inl (inr y)) = 1 := by
    simpa only [Site, Fintype.sum_sum_type, left, target, Nat.one_mul, Nat.zero_mul,
      Finset.sum_const_zero, Nat.zero_add, Nat.add_zero] using prod (inr (inl d₀)) (inl (inr y))
  choose f hf using fun x => oneHot _ (pickX x)
  choose g hg using fun y => oneHot _ (pickY y)
  refine ⟨f, g, ?_, ?_⟩
  · intro x d
    have he (y : Y) : C (inl (inr y)) (inr (inr d)) = if g y = d then 1 else 0 := by
      rw [hC.1, hg y d]
      exact if_congr eq_comm rfl rfl
    simpa only [Site, Fintype.sum_sum_type, left, target, Nat.zero_mul,
      Finset.sum_const_zero, Nat.zero_add, Nat.add_zero, he] using prod (inl (inl x)) (inr (inr d))
  · intro y d
    have he (x : X) : C (inl (inl x)) (inr (inl d)) = if f x = d then 1 else 0 := by
      rw [hC.1, hf x d]
      exact if_congr eq_comm rfl rfl
    simpa only [Site, Fintype.sum_sum_type, left, target, Nat.zero_mul,
      Finset.sum_const_zero, Nat.zero_add, Nat.add_zero, he] using prod (inl (inr y)) (inr (inl d))

end Prescribed
