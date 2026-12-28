import AstraLive.SparseBase

noncomputable section
namespace GraphPolynomial
open Finset Peel

variable {n : ℕ} {A : Mat n}

namespace Claw

lemma score_adj (ha : Simple A) (hf : four A) {x y : Fin n} (h : A x y = 1) :
    deg A x + deg A y = 4 := by
  rcases lt_trichotomy x y with l | rfl | l
  · exact hf (x,y) (edge_iff.mpr ⟨l,h⟩)
  · rw [ha.1] at h
    contradiction
  · rw [add_comm]
    exact hf (y,x) (edge_iff.mpr ⟨l,(ha.2.1 y x).trans h⟩)

lemma center (ha : Simple A) (ht : (edges A).card < (active A).card) (hf : four A) :
    ∃ c, deg A c = 3 := by
  have hsum : ∑ x ∈ active A, deg A x < ∑ _x ∈ active A, (2 : ℕ) := by
    apply lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ (active A)))
    rw [degrees ha, sum_const, smul_eq_mul]
    omega
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_sum_lt hsum
  have hpos : 0 < deg A x := card_pos.mpr (mem_filter.mp hx).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nbr A univ x).card by rwa [← deg_eq ha])
  have hy' := score_adj ha hf (mem_filter.mp hy).2
  exact ⟨y, by omega⟩

lemma closed (ha : Simple A) (hf : four A) {c : Fin n} (hc : deg A c = 3)
    {i j : Fin n} (hi : i ∈ insert c (nbr A univ c)) (h : A i j = 1) :
    j ∈ insert c (nbr A univ c) ∧ (i = c ∨ j = c) := by
  rcases mem_insert.mp hi with rfl | hi
  · exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩), Or.inl rfl⟩
  have hci := (mem_filter.mp hi).2
  have hi' := score_adj ha hf hci
  have hcard : (nbr A univ i).card ≤ 1 := by rw [← deg_eq ha]; omega
  have hj : j = c := card_le_one_iff.mp hcard (mem_filter.mpr ⟨mem_univ _,h⟩)
    (mem_filter.mpr ⟨mem_univ _,(ha.2.1 i c).trans hci⟩)
  exact ⟨hj ▸ mem_insert_self _ _, Or.inr hj⟩

lemma all_star (ha : Simple A) (hs : ¬ Split A) (hf : four A) {c : Fin n} (hc : deg A c = 3) :
    edges A = star A c := by
  let S := insert c (nbr A univ c)
  have cut (e : Pair n) (he : e ∈ edges A) :
      (ends e ⊆ S ∧ c ∈ ends e) ∨ ends e ⊆ Sᶜ := by
    have h := (edge_iff.mp he).2
    rw [ends_sub, ends_sub, in_ends, mem_compl, mem_compl]
    by_cases hi : e.1 ∈ S
    · obtain ⟨hj,hc'⟩ := closed ha hf hc hi h
      exact Or.inl ⟨⟨hi,hj⟩, hc'.imp Eq.symm Eq.symm⟩
    · exact Or.inr ⟨hi, fun hj => hi (closed ha hf hc hj ((ha.2.1 _ _).trans h)).1⟩
  have hw : (within A S).Nonempty := by
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (star A c).card from (show 0 < deg A c by omega))
    obtain ⟨he,hc'⟩ := mem_filter.mp hf
    exact ⟨f, within_iff.mpr ⟨he, ((cut _ he).resolve_right
      (fun h => mem_compl.mp (h hc') (mem_insert_self _ _))).1⟩⟩
  apply Subset.antisymm _ (filter_subset _ _)
  intro e he
  rcases cut _ he with h|h
  · exact mem_filter.mpr ⟨he,h.2⟩
  · exact (hs ⟨S,hw,⟨e,within_iff.mpr ⟨he,h⟩⟩, fun f hf => (cut f hf).imp And.left id⟩).elim

lemma mk (ha : Simple A) {c : Fin n} (hc : deg A c = 3) (hs : edges A = star A c) :
    claw A ∧ (edges A).card = 3 := by
  have hcard : (edges A).card = 3 := by rw [hs]; exact hc
  have hn : (nbr A univ c).card = 3 := (deg_eq ha c).symm.trans hc
  let g := (nbr A univ c).orderEmbOfFin hn
  let f : Fin 4 → Fin n := Fin.cons c (⇑g)
  have hi : Function.Injective f := by
    refine Fin.cons_injective_iff.mpr ⟨?_, g.injective⟩
    rw [Finset.range_orderEmbOfFin]
    simp [nbr, ha.1]
  refine ⟨⟨f, hi, eq_of_subset_of_card_le ?_ ?_⟩, hcard⟩
  · intro e he
    have he' : e ∈ star A c := hs ▸ he
    obtain ⟨hl, h⟩ := edge_iff.mp he
    have hp : ∃ y ∈ nbr A univ c, e = pair c y := by
      rcases in_ends.mp (mem_filter.mp he').2 with rfl | rfl
      · exact ⟨e.2, mem_filter.mpr ⟨mem_univ _,h⟩,
          by simp [pair, min_eq_left hl.le, max_eq_right hl.le]⟩
      · exact ⟨e.1, mem_filter.mpr ⟨mem_univ _,(ha.2.1 _ _).trans h⟩,
          by simp [pair, min_eq_right hl.le, max_eq_left hl.le]⟩
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := (show y ∈ Set.range (⇑g) by rw [Finset.range_orderEmbOfFin]; exact hy)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  · rw [hcard]
    exact (card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _)

end Claw

theorem four_claw {n : ℕ} {A : Mat n} (ha : Simple A) (hs : ¬ Split A)
    (ht : (edges A).card < (active A).card) (hf : four A) :
    claw A ∧ (edges A).card = 3 := by
  obtain ⟨c,hc⟩ := Claw.center ha ht hf
  exact Claw.mk ha hc (Claw.all_star ha hs hf hc)

end GraphPolynomial
