import AstraLive.Assembly

theorem CommutingTransformations.maximum (X : Type) [Fintype X] [DecidableEq X]
    (hne : Nonempty X) :
    let n := Fintype.card X
    let best := (Finset.range (n + 1)).sup fun r => r ^ (n - r)
    let bound := if n ≤ 6 then 2 ^ (n - 1) else 1 + best
    let comm := fun M : Finset (X → X) => ∀ f ∈ M, ∀ g ∈ M, f ∘ g = g ∘ f
    let shape := fun M : Finset (X → X) =>
      if n ≤ 6 then
        (∃ z : X, ∀ f, f ∈ M ↔ ∀ x, f x = x ∨ f x = z) ∨
        (n = 2 ∧ ∀ f, f ∈ M ↔ Function.Bijective f)
      else
        ∃ R : Finset X, ∃ z ∈ R, R.card ^ (n - R.card) = best ∧
          ∀ f, f ∈ M ↔ f = id ∨ ((∀ x, f x ∈ R) ∧ ∀ x ∈ R, f x = z)
    (∃ M, comm M ∧ M.card = bound) ∧
    (∀ M, comm M → M.card ≤ bound) ∧
    (∀ M, (comm M ∧ M.card = bound) ↔ shape M) := by
  refine ⟨CommutingTransformations.attain hne, ?_, ?_⟩
  · exact fun M hM => (CommutingTransformations.classification hne M hM).1
  · intro M
    exact ⟨fun h => (CommutingTransformations.classification hne M h.1).2 h.2,
      CommutingTransformations.shape_suffices M⟩
