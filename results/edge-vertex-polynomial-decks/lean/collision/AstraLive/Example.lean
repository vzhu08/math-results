import AstraLive.SparseBase

open Finset
noncomputable section
namespace GraphPolynomial

private lemma sorted_pair {n : ℕ} {x y : Fin n} (h : x ≠ y) :
    (pair x y).1 < (pair x y).2 := by
  rcases lt_or_gt_of_ne h with h|h
  · simpa only [pair, min_eq_left h.le, max_eq_right h.le] using h
  simpa only [pair, min_eq_right h.le, max_eq_left h.le] using h

/-- Realize a set of sorted edges on the ambient vertex type. All vertices
outside the listed endpoints remain isolated. -/
private lemma realize_edges {n : ℕ} (E : Finset (Pair n)) (hs : ∀ e ∈ E, e.1 < e.2) :
    ∃ A : Mat n, Simple A ∧ edges A = E := by
  let A : Mat n := Matrix.of fun i j => if pair i j ∈ E then 1 else 0
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hn : pair i i ∉ E := by
      intro h
      have he := hs _ h
      simp [pair] at he
    simp [A, hn]
  · intro i j
    have hp : pair i j = pair j i := by rw [pair,pair,min_comm i j,max_comm i j]
    simp only [A, Matrix.of_apply]
    rw [hp]
  · intro i j
    simp only [A, Matrix.of_apply]
    split <;> simp
  ext e
  rw [Peel.edge_iff]
  by_cases h : e.1 < e.2
  · simp [A, h, pair, min_eq_left h.le, max_eq_right h.le]
  simp [h, show e ∉ E from fun he => h (hs e he)]

theorem example_models {n : ℕ} (h : 4 ≤ n) :
    ∃ A B : Mat n, Simple A ∧ Simple B ∧ 0 < (edges A).card ∧
      0 < (edges B).card ∧ triangle A ∧ claw B := by
  let f : Fin 3 → Fin n := Fin.castLE (by omega)
  let g : Fin 4 → Fin n := Fin.castLE h
  have hf : Function.Injective f := Fin.castLE_injective _
  have hg : Function.Injective g := Fin.castLE_injective _
  obtain ⟨A,ha,he⟩ := realize_edges {pair (f 0) (f 1), pair (f 1) (f 2), pair (f 2) (f 0)}
    (by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> exact sorted_pair (hf.ne (by decide)))
  obtain ⟨B,hb,he'⟩ := realize_edges {pair (g 0) (g 1), pair (g 0) (g 2), pair (g 0) (g 3)}
    (by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> exact sorted_pair (hg.ne (by decide)))
  refine ⟨A,B,ha,hb,?_,?_,⟨f,hf,he⟩,⟨g,hg,he'⟩⟩
  · rw [he]
    exact card_pos.mpr (insert_nonempty _ _)
  rw [he']
  exact card_pos.mpr (insert_nonempty _ _)

end GraphPolynomial
