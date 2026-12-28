import AstraLive.Classify

theorem GraphPolynomial.edgeVertexEqualOrder :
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
    ∀ A B : M, simple A → simple B →
      (edges A).card = n → (edges B).card = n →
      deck A del = deck B del → deck A pin = deck B pin →
      Matrix.charpoly A = Matrix.charpoly B := by
  intro n hp V M simple edges del pin deck A B ha hb hm hm' he hd
  exact GraphPolynomial.equal_order hp ha hb hm hm' ⟨he,hd⟩
