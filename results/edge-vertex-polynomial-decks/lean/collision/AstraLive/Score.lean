import AstraLive.GraphBase

noncomputable section
namespace GraphPolynomial
open Matrix Polynomial

variable {n : ℕ} {A B : Mat n}

private lemma comp_charpoly (A : Mat n) (p : ℤ[X]) :
    A.charpoly.comp p = (Matrix.scalar _ p - C.mapMatrix A).det := by
  rw [← Matrix.eval_charpoly, RingHom.mapMatrix_apply, Matrix.charpoly_map, Polynomial.eval_map]
  rfl

/-- Factor the characteristic polynomial of the square at X². -/
private lemma charpoly_sq (A : Mat n) :
    expand ℤ 2 (A ^ 2).charpoly =
      (-1 : ℤ[X]) ^ Fintype.card (Fin n) * A.charpoly.comp (-X) * A.charpoly := by
  have hc := Matrix.scalar_commute (X : ℤ[X]) (fun _ => Commute.all _ _) (C.mapMatrix A)
  have hlin := comp_charpoly A X
  rw [comp_X] at hlin
  rw [expand_eq_comp_X_pow, comp_charpoly, map_pow, map_pow, hc.sq_sub_sq, Matrix.det_mul,
    comp_charpoly, map_neg, ← Matrix.det_neg, neg_sub, sub_neg_eq_add, add_comm, ← hlin]

private lemma trace_sq (ha : Simple A) :
    (A ^ 2).trace = 2 * (edges A).card := by
  let F (i j : Fin n) : ℤ := if i < j ∧ A i j = 1 then 1 else 0
  have he (i j : Fin n) : A i j * A j i = F i j + F j i := by
    rcases lt_trichotomy i j with h | h | h
    · rw [ha.2.1 j i]
      rcases ha.2.2 i j with ht | ht <;> simp [F, h, h.not_gt, ht]
    · subst j
      simp [F, ha.1]
    · rw [ha.2.1 i j]
      rcases ha.2.2 j i with ht | ht <;> simp [F, h, h.not_gt, ht]
  have hs : (∑ i, ∑ j, F i j) = (edges A).card := by
    rw [edges, ← Finset.sum_boole, Fintype.sum_prod_type]
  rw [sq, two_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, he, Finset.sum_add_distrib]
  rw [hs, Finset.sum_comm, hs]

theorem card_of_charpoly {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B)
    (h : A.charpoly = B.charpoly) : (edges A).card = (edges B).card := by
  have hsq : (A ^ 2).charpoly = (B ^ 2).charpoly := by
    apply expand_injective (n := 2) (by decide)
    rw [charpoly_sq, charpoly_sq, h]
  have he : (A ^ 2).trace = (B ^ 2).trace := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hsq]
  rw [trace_sq ha, trace_sq hb] at he
  omega

private lemma simple_pin (ha : Simple A) (e : Pair n) : Simple (pin A e) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [pin, ha.1]
  · simp only [pin, Matrix.of_apply, ha.2.1 i j]
    split_ifs <;> first | rfl | tauto
  · simp only [pin, Matrix.of_apply]
    split
    · exact Or.inl rfl
    · exact ha.2.2 i j

private lemma edges_pin (A : Mat n) (e : Pair n) :
    edges (pin A e) = edges A \ (star A e.1 ∪ star A e.2) := by
  ext q
  simp only [star, edges, ends, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    eq_comm (a := e.1) (b := q.1), eq_comm (a := e.1) (b := q.2),
    eq_comm (a := e.2) (b := q.1), eq_comm (a := e.2) (b := q.2)]
  simp only [pin, Matrix.of_apply]
  split
  · simp only [zero_ne_one, and_false]
    tauto
  · tauto

private lemma star_inter {e : Pair n} (he : e ∈ edges A) :
    star A e.1 ∩ star A e.2 = {e} := by
  ext q
  simp only [star, ends, Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hq, h₁⟩, _, h₂⟩
    have hq' := (Finset.mem_filter.mp hq).2.1
    have he' := (Finset.mem_filter.mp he).2.1
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · omega
    · exact Prod.ext h₁.symm h₂.symm
    · omega
    · omega
  · rintro rfl
    exact ⟨⟨he, Or.inl rfl⟩, he, Or.inr rfl⟩

private lemma card_pin_add_score {e : Pair n} (he : e ∈ edges A) :
    (edges (pin A e)).card + score A e = (edges A).card + 1 := by
  have hs : star A e.1 ∪ star A e.2 ⊆ edges A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hu := Finset.card_union_add_card_inter (star A e.1) (star A e.2)
  rw [star_inter he, Finset.card_singleton] at hu
  rw [edges_pin, score, ← hu, ← add_assoc, Finset.card_sdiff_add_card_eq_card hs]

theorem score_of_pin {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B)
    (hm : (edges A).card = (edges B).card) {e f : Pair n}
    (he : e ∈ edges A) (hf : f ∈ edges B)
    (h : (pin A e).charpoly = (pin B f).charpoly) : score A e = score B f := by
  have hp := card_of_charpoly (simple_pin ha e) (simple_pin hb f) h
  have hc := card_pin_add_score he
  rw [hp, hm, ← card_pin_add_score hf] at hc
  exact Nat.add_left_cancel hc

end GraphPolynomial
