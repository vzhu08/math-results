import AstraLive.GraphBase

open Finset
namespace GraphPolynomial.CycleAux

variable {n : ℕ} {A : Mat n} {S : Finset (Fin n)} {x y z : Fin n}

/-- A path is encoded by the two end deficits and the absence of cyclic subsets.
The endpoints coincide on a path with a single vertex. -/
structure Chain (A : Mat n) (S : Finset (Fin n)) (x y : Fin n) : Prop where
  left : x ∈ S
  right : y ∈ S
  degree : ∀ i ∈ S, (nbr A S i).card + (if i = x then 1 else 0) +
    (if i = y then 1 else 0) = 2
  thin : ∀ U : Finset (Fin n), U ⊆ S → U.Nonempty → ∃ i ∈ U, (nbr A U i).card < 2

lemma Chain.flip (p : Chain A S x y) : Chain A S y x := by
  refine ⟨p.right, p.left, ?_, p.thin⟩
  intro i hi
  rw [add_right_comm]
  exact p.degree i hi

lemma mem_nbr : y ∈ nbr A S x ↔ y ∈ S ∧ A x y = 1 := Finset.mem_filter

lemma not_self (ha : Simple A) (x : Fin n) (S : Finset (Fin n)) : x ∉ nbr A S x := by
  rw [mem_nbr, ha.1]
  simp

lemma loss (ha : Simple A) (hx : x ∈ S) (hi : y ∈ S) :
    (nbr A (S.erase x) y).card + (if y ∈ nbr A S x then 1 else 0) =
      (nbr A S y).card := by
  have he : nbr A (S.erase x) y = (nbr A S y).erase x := by
    ext i
    simp only [mem_nbr, mem_erase, and_assoc]
  have hiff : y ∈ nbr A S x ↔ x ∈ nbr A S y := by
    rw [mem_nbr, mem_nbr, ha.2.1 x y]
    simp [hx, hi]
  rw [he]
  by_cases h : y ∈ nbr A S x
  · rw [ite_eq_left h, card_erase_of_mem (hiff.mp h)]
    have := card_pos.mpr (show (nbr A S y).Nonempty from ⟨x,hiff.mp h⟩)
    omega
  rw [ite_eq_right h, erase_eq_of_notMem (hiff.not.mp h), add_zero]

lemma Chain.singleton (ha : Simple A) (p : Chain A S x x) : S = {x} := by
  have hx : (nbr A S x).card = 0 := by
    have h := p.degree x p.left
    simp only [ite_true] at h
    omega
  have he := Finset.card_eq_zero.mp hx
  by_contra hs
  have hne : (S.erase x).Nonempty := by
    by_contra! h
    apply hs
    ext i
    by_cases hi : i = x
    · simp [hi, p.left]
    have hm : i ∉ S.erase x := by simp [h]
    simpa [hi] using hm
  obtain ⟨i, hi, hd⟩ := p.thin _ (erase_subset x S) hne
  obtain ⟨hne, hi⟩ := mem_erase.mp hi
  have h := loss ha p.left hi
  have h' := p.degree i hi
  simp [he, hne] at h h'
  omega

lemma Chain.step (ha : Simple A) (p : Chain A S x y) (hne : x ≠ y) :
    ∃ z, nbr A S x = {z} ∧ Chain A (S.erase x) z y := by
  have hx : (nbr A S x).card = 1 := by
    have h := p.degree x p.left
    simp only [ite_true, hne, ite_false] at h
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hx
  have hz' : z ∈ nbr A S x := by simp [hz]
  have hzx : z ≠ x := fun h => not_self ha x S (h ▸ hz')
  refine ⟨z, hz, mem_erase.mpr ⟨hzx, (mem_nbr.mp hz').1⟩,
    mem_erase.mpr ⟨hne.symm, p.right⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨hix,hi⟩ := mem_erase.mp hi
    have H := loss ha p.left hi
    have H' := p.degree i hi
    simp only [hz, mem_singleton] at H
    simp only [hix, ite_false, add_zero] at H'
    rw [H, H']
  exact fun U hU => p.thin U (hU.trans (erase_subset x S))

lemma cut_vertex (ha : Simple A) (hd : ∀ i ∈ S, (nbr A S i).card = 2)
    (hc : ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ i ∈ U, (nbr A U i).card < 2)
    (hx : x ∈ S) (hyz : y ≠ z) (hrow : nbr A S x = {y,z}) :
    Chain A (S.erase x) y z := by
  have hmem (i : Fin n) (hi : i ∈ nbr A S x) : i ∈ S.erase x := by
    refine mem_erase.mpr ⟨?_, (mem_nbr.mp hi).1⟩
    rintro rfl
    exact not_self ha _ _ hi
  refine ⟨hmem _ (by simp [hrow]), hmem _ (by simp [hrow]), ?_, ?_⟩
  · intro i hi
    have hi' := (mem_erase.mp hi).2
    have he := loss ha hx hi'
    rw [hd i hi', hrow] at he
    simp only [mem_insert, mem_singleton] at he
    by_cases hiy : i = y
    · subst i
      simpa [hyz] using he
    simpa [hiy] using he
  intro U hU
  apply hc U
  exact ⟨hU.trans (erase_subset x S), fun h => notMem_erase x S (hU (h hx))⟩

lemma cut_at_edge (ha : Simple A) (hd : ∀ i ∈ S, (nbr A S i).card = 2)
    (hc : ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ i ∈ U, (nbr A U i).card < 2)
    (hx : x ∈ S) (hy : y ∈ nbr A S x) :
    ∃ z, y ≠ z ∧ nbr A S x = {y,z} ∧ Chain A (S.erase x) y z := by
  have hh : ∃ z, y ≠ z ∧ nbr A S x = {y,z} := by
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (hd x hx)
    rw [he] at hy
    rcases mem_insert.mp hy with h | h
    · subst i
      exact ⟨j,hij,he⟩
    have h' := mem_singleton.mp h
    subst j
    exact ⟨i,hij.symm,he.trans (pair_comm i y)⟩
  obtain ⟨z,hz,hrow⟩ := hh
  exact ⟨z,hz,hrow,cut_vertex ha hd hc hx hz hrow⟩


lemma within_info {e : Pair n} (he : e ∈ within A S) :
    e.1 ≠ e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ A e.1 e.2 = 1 := by
  obtain ⟨he', hs⟩ := mem_filter.mp he
  obtain ⟨_, h, ha⟩ := mem_filter.mp he'
  exact ⟨h.ne, hs (by simp [ends]), hs (by simp [ends]), ha⟩

lemma del_simple (ha : Simple A) (e : Pair n) : Simple (del A e) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [del, ha.1]
  · simp only [del, Matrix.of_apply, ha.2.1 i j]
    simp only [and_comm, or_comm]
  · simp only [del, Matrix.of_apply]
    split
    · exact Or.inl rfl
    exact ha.2.2 i j

lemma del_degrees (ha : Simple A) (hd : ∀ i ∈ S, (nbr A S i).card = 2)
    {e : Pair n} (he : e ∈ within A S) (i : Fin n) (hi : i ∈ S) :
    (nbr (del A e) S i).card + (if i = e.1 then 1 else 0) +
      (if i = e.2 then 1 else 0) = 2 := by
  obtain ⟨hne, hu, hv, hav⟩ := within_info he
  by_cases hu' : i = e.1
  · subst i
    have hh : nbr (del A e) S e.1 = (nbr A S e.1).erase e.2 := by
      ext j
      by_cases h : j = e.2 <;> simp [mem_nbr, del, h, hne]
    rw [hh, card_erase_of_mem (mem_nbr.mpr ⟨hv,hav⟩), hd _ hu]
    simp [hne]
  by_cases hv' : i = e.2
  · subst i
    have hh : nbr (del A e) S e.2 = (nbr A S e.2).erase e.1 := by
      ext j
      by_cases h : j = e.1 <;> simp [mem_nbr, del, h, hne.symm]
    rw [hh, card_erase_of_mem (mem_nbr.mpr ⟨hu, (ha.2.1 e.2 e.1).trans hav⟩), hd _ hv]
    simp [hne.symm]
  have hh : nbr (del A e) S i = nbr A S i := by
    ext j
    simp [mem_nbr, del, hu', hv']
  simp [hh, hd i hi, hu', hv']

lemma cut_edge (ha : Simple A) (hd : ∀ i ∈ S, (nbr A S i).card = 2)
    (hc : ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ i ∈ U, (nbr A U i).card < 2)
    {e : Pair n} (he : e ∈ within A S) : Chain (del A e) S e.1 e.2 := by
  obtain ⟨hne, hu, hv, _⟩ := within_info he
  refine ⟨hu, hv, del_degrees ha hd he, ?_⟩
  intro U hU hneU
  by_cases h : U = S
  · subst U
    have H := del_degrees ha hd he e.1 hu
    simp [hne] at H
    exact ⟨e.1, hu, by omega⟩
  obtain ⟨i, hi, hdeg⟩ := hc U (Finset.ssubset_iff_subset_ne.mpr ⟨hU,h⟩) hneU
  refine ⟨i,hi,lt_of_le_of_lt (card_le_card ?_) hdeg⟩
  intro j hj
  obtain ⟨hj,heq⟩ := mem_nbr.mp hj
  refine mem_nbr.mpr ⟨hj,?_⟩
  simp only [del, Matrix.of_apply] at heq
  split at heq
  · contradiction
  exact heq

end GraphPolynomial.CycleAux
