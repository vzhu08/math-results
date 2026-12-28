import AstraLive.SparseBase

noncomputable section
namespace GraphPolynomial
open Matrix Polynomial

variable {n m : ℕ} {A B : Mat n} {S : Finset (Fin n)}

namespace Pad

def pull (A : Mat n) (i : Fin m ↪o Fin n) : Mat m := A.submatrix i i

def lift (i : Fin m ↪o Fin n) : Pair m ↪ Pair n := i.toEmbedding.prodMap i.toEmbedding

lemma active_of_end {e : Pair n} (he : e ∈ edges A) {i : Fin n}
    (hi : i ∈ ends e) : i ∈ active A :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, Finset.mem_filter.mpr ⟨he, hi⟩⟩⟩

lemma col_zero (ha : Simple A) (hs : active A ⊆ S) (i j : Fin n) (hj : j ∉ S) :
    A i j = 0 := by
  rcases ha.2.2 i j with h | h
  · exact h
  obtain ⟨e,he,he'⟩ := Peel.edge_of_adj ha h
  exact (hj (hs (active_of_end he (by rw [he']; simp)))).elim

/-- Split off the zero columns indexed by the complement of S. -/
lemma factor (hc : S.card = m) (hz : ∀ i j, j ∉ S → A i j = 0) :
    A.charpoly = (pull A (S.orderEmbOfFin hc)).charpoly * X ^ (n - m) := by
  let D := {i : Fin n // i ∉ S}
  let i := S.orderEmbOfFin hc
  let p : (Fin m ⊕ D) ≃ Fin n :=
    (Equiv.sumCongr (S.orderIsoOfFin hc).toEquiv (Equiv.refl D)).trans
      (Equiv.sumCompl (· ∈ S))
  let C := A.submatrix (fun x : D => x.val) i
  have hf : Matrix.reindex p.symm p.symm A = Matrix.fromBlocks (pull A i) 0 C (0 : Matrix D D ℤ) := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases x with
    | inl x =>
      cases y with
      | inl y => rfl
      | inr y => exact hz _ _ y.property
    | inr x =>
      cases y with
      | inl y => rfl
      | inr y => exact hz _ _ y.property
  have hD : Fintype.card D = n - m := by
    rw [Fintype.card_subtype_compl (· ∈ S), Fintype.card_fin, Fintype.card_coe, hc]
  rw [← Matrix.charpoly_reindex p.symm A, hf, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_zero, hD]

lemma edge_lift (hs : active A ⊆ S) (hc : S.card = m) :
    (edges (pull A (S.orderEmbOfFin hc))).map (lift (S.orderEmbOfFin hc)) = edges A := by
  let i := S.orderEmbOfFin hc
  have pre {x : Fin n} (hx : x ∈ active A) : ∃ j, i j = x := by
    change x ∈ Set.range (S.orderEmbOfFin hc)
    rw [Finset.range_orderEmbOfFin]
    exact hs hx
  ext e
  constructor
  · intro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hl,hv⟩ := Peel.edge_iff.mp hq
    exact Peel.edge_iff.mpr ⟨i.strictMono hl, hv⟩
  · intro he
    obtain ⟨x,hx⟩ := pre (active_of_end he (Peel.in_ends.mpr (Or.inl rfl)))
    obtain ⟨y,hy⟩ := pre (active_of_end he (Peel.in_ends.mpr (Or.inr rfl)))
    refine Finset.mem_map.mpr ⟨(x,y), Peel.edge_iff.mpr ⟨?_, ?_⟩, Prod.ext hx hy⟩
    · apply i.lt_iff_lt.mp
      change i x < i y
      rw [hx, hy]
      exact (Peel.edge_iff.mp he).1
    · change A (i x) (i y) = 1
      rw [hx, hy]
      exact (Peel.edge_iff.mp he).2

lemma pull_del (A : Mat n) (i : Fin m ↪o Fin n) (e : Pair m) :
    pull (del A (lift i e)) i = del (pull A i) e := by
  ext x y
  change del A (i e.1, i e.2) (i x) (i y) = _
  simp only [del, pull, Matrix.of_apply, Matrix.submatrix_apply, i.injective.eq_iff]

lemma pull_pin (A : Mat n) (i : Fin m ↪o Fin n) (e : Pair m) :
    pull (pin A (lift i e)) i = pin (pull A i) e := by
  ext x y
  change pin A (i e.1, i e.2) (i x) (i y) = _
  simp only [pin, pull, Matrix.of_apply, Matrix.submatrix_apply, i.injective.eq_iff]

lemma deck_factor (ha : Simple A) (hs : active A ⊆ S) (hc : S.card = m)
    (f : Mat n → Pair n → Mat n) (g : Mat m → Pair m → Mat m)
    (hz : ∀ e x y, A x y = 0 → f A e x y = 0)
    (hf : ∀ i : Fin m ↪o Fin n, ∀ e, pull (f A (lift i e)) i = g (pull A i) e) :
    deck A f = (deck (pull A (S.orderEmbOfFin hc)) g).map (· * X ^ (n - m)) := by
  unfold deck
  rw [← edge_lift hs hc, Finset.map_val, Multiset.map_map, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  simp only [Function.comp_apply]
  rw [factor hc (fun x y h => hz _ x y (col_zero ha hs x y h)), hf]

lemma trim (ha : Simple A) (hm : (edges A).card = m) (hs : (active A).card ≤ m) (hmn : m ≤ n) :
    ∃ A' : Mat m, Simple A' ∧ (edges A').card = m ∧
      A.charpoly = A'.charpoly * X ^ (n - m) ∧
      deck A del = (deck A' del).map (· * X ^ (n - m)) ∧
      deck A pin = (deck A' pin).map (· * X ^ (n - m)) := by
  obtain ⟨S, hS, hc⟩ := Finset.exists_superset_card_eq hs (by simpa using hmn)
  let i := S.orderEmbOfFin hc
  refine ⟨pull A i, ?_, ?_, factor hc (col_zero ha hS), ?_, ?_⟩
  · exact ⟨fun x => ha.1 (i x), fun x y => ha.2.1 (i x) (i y),
      fun x y => ha.2.2 (i x) (i y)⟩
  · simpa only [Finset.card_map] using (congrArg Finset.card (edge_lift hS hc)).trans hm
  · exact deck_factor ha hS hc del del (fun e x y h => by simp [del, h]) (pull_del A)
  · exact deck_factor ha hS hc pin pin (fun e x y h => by simp [pin, h]) (pull_pin A)

end Pad

theorem trim_equal {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B)
    (hd : agree A B) (hp : 0 < (edges A).card)
    (ha' : (active A).card ≤ (edges A).card)
    (hb' : (active B).card ≤ (edges A).card) : A.charpoly = B.charpoly := by
  by_cases hmn : (edges A).card ≤ n
  · have hm : (edges B).card = (edges A).card := by
      simpa only [deck, Multiset.card_map, Finset.card_val] using congrArg Multiset.card hd.1.symm
    obtain ⟨A',ha₁,ha₂,ha₃,ha₄,ha₅⟩ := Pad.trim ha rfl ha' hmn
    obtain ⟨B',hb₁,hb₂,hb₃,hb₄,hb₅⟩ := Pad.trim hb hm hb' hmn
    have hi : Function.Injective (fun p : ℤ[X] => p * X ^ (n - (edges A).card)) := by
      intro p q h
      exact mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) h
    have hd' : agree A' B' :=
      ⟨(Multiset.map_eq_map hi).mp (ha₄.symm.trans (hd.1.trans hb₄)),
        (Multiset.map_eq_map hi).mp (ha₅.symm.trans (hd.2.trans hb₅))⟩
    rw [ha₃, hb₃, equal_order hp ha₁ hb₁ ha₂ hb₂ hd']
  · obtain ⟨e,_⟩ := Finset.card_pos.mp hp
    exact ((edgeDeckCoefficients n (Nat.zero_lt_of_lt e.1.isLt)).2 A B ha hb hd.1 hd.2).2
      (Nat.lt_of_not_ge hmn)

end GraphPolynomial
