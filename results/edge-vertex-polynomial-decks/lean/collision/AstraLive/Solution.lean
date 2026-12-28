import AstraLive.AllOrders

open GraphPolynomial GraphPolynomial.Collision

theorem GraphPolynomial.edgeVertexOnlyCollision :
    ∀ n : ℕ, 0 < n →
    let V := Fin n
    let M := Matrix V V ℤ
    let simple := fun A : M =>
      (∀ i, A i i = 0) ∧ (∀ i j, A i j = A j i) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1)
    let edges := fun A : M =>
      (Finset.univ : Finset (V × V)).filter fun e => e.1 < e.2 ∧ A e.1 e.2 = 1
    let del := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if (i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1) then 0 else A i j
    let pin := fun (A : M) (e : V × V) => Matrix.of fun i j =>
      if i = e.1 ∨ j = e.1 ∨ i = e.2 ∨ j = e.2 then 0 else A i j
    let deck := fun (A : M) (f : M → V × V → M) =>
      (edges A).val.map fun e => Matrix.charpoly (f A e)
    let pair := fun i j : V => (min i j, max i j)
    let triangle := fun A : M =>
      ∃ f : Fin 3 → V, Function.Injective f ∧
        edges A = {pair (f 0) (f 1), pair (f 1) (f 2), pair (f 2) (f 0)}
    let claw := fun A : M =>
      ∃ f : Fin 4 → V, Function.Injective f ∧
        edges A = {pair (f 0) (f 1), pair (f 0) (f 2), pair (f 0) (f 3)}
    let collide := fun A B : M =>
      deck A del = deck B del ∧ deck A pin = deck B pin ∧
      Matrix.charpoly A ≠ Matrix.charpoly B
    (∀ A B : M, simple A → simple B →
      (0 < (edges A).card) → (0 < (edges B).card) →
      (collide A B ↔ (triangle A ∧ claw B) ∨ (claw A ∧ triangle B))) ∧
    (4 ≤ n → ∃ A B : M, simple A ∧ simple B ∧
      0 < (edges A).card ∧ 0 < (edges B).card ∧ collide A B) := by
  intro n hp V M simple edges del pin deck pair triangle claw collide
  have iff' (A B : M) : collide A B ↔ GraphPolynomial.collide A B :=
    and_assoc.symm
  constructor
  · intro A B ha hb hm _
    rw [iff']
    refine ⟨characterize hp ha hb hm,?_⟩
    rintro (⟨ht,hc⟩ | ⟨hc,ht⟩)
    · exact build ha hb ht hc
    · exact Collision.swap (build hb ha ht hc)
  · intro h
    obtain ⟨A,B,ha,hb,hm,hm',ht,hc⟩ := example_models h
    exact ⟨A,B,ha,hb,hm,hm',(iff' A B).mpr (build ha hb ht hc)⟩
