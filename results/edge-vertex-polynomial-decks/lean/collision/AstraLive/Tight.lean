import AstraLive.Degrees

open Finset
noncomputable section
namespace GraphPolynomial
namespace Peel
variable {n : ℕ} {A : Mat n} {S T : Finset (Fin n)} {x y : Fin n} {e f : Pair n}

lemma unique_tight {S : Finset (Fin n)} (ha : Simple A) (hi : ¬ Isolate A univ)
    (hn : ¬ Split A) (hm : (edges A).card ≤ n) (hs : S.Nonempty) (ht : T.Nonempty)
    (hS : S.card ≤ (within A S).card) (hT : T.card ≤ (within A T).card)
    (hd : Disjoint S T) : False := by
  have hp : S ≠ univ := by
    obtain ⟨x,hx⟩ := ht
    rintro rfl
    exact disjoint_left.mp hd (mem_univ _) hx
  obtain ⟨x,hx,y,hy,hxy⟩ := cross ha hi hn hs hp
  by_cases h : y ∈ T
  · obtain ⟨e,he,he'⟩ := edge_of_adj ha hxy
    have hdis : Disjoint (within A S) (within A T) := by
      refine disjoint_left.mpr fun f hf hf' => ?_
      exact disjoint_left.mp hd ((ends_sub.mp (within_iff.mp hf).2).1)
        ((ends_sub.mp (within_iff.mp hf').2).1)
    have hlt : within A S ∪ within A T ⊂ within A (S ∪ T) := by
      refine ⟨union_subset (within_mono subset_union_left) (within_mono subset_union_right), ?_⟩
      intro hsub
      have hmem : e ∈ within A (S ∪ T) :=
        within_iff.mpr ⟨he,by rw [he']; simp [insert_subset_iff,hx,h]⟩
      rcases mem_union.mp (hsub hmem) with he₁|he₂
      · exact hy ((within_iff.mp he₁).2 (by rw [he']; simp))
      exact disjoint_left.mp hd hx ((within_iff.mp he₂).2 (by rw [he']; simp))
    have h₁ := card_lt_card hlt
    have h₂ := sparse ha hi hn hm (show (S ∪ T).Nonempty from hs.mono subset_union_left)
    rw [card_union_of_disjoint hdis] at h₁
    rw [card_union_of_disjoint hd] at h₂
    omega
  · have hg := grow ha hx hy hxy
    exact unique_tight ha hi hn hm (insert_nonempty y S) ht
      (by rw [card_insert_of_notMem hy]; omega) hT (disjoint_insert_left.mpr ⟨h,hd⟩)
termination_by n - S.card
decreasing_by
  have h := card_le_univ (insert y S)
  rw [card_insert_of_notMem hy,Fintype.card_fin] at h
  rw [card_insert_of_notMem hy]
  omega

lemma min_two (ha : Simple A) (hi : ¬ Isolate A univ) (hn : ¬ Split A)
    (hm : (edges A).card ≤ n) (hs : S.Nonempty)
    (hd : ∀ x ∈ S, 2 ≤ (nbr A S x).card) :
    S.card = (within A S).card ∧ ∀ x ∈ S, (nbr A S x).card = 2 := by
  have hc := sparse ha hi hn hm hs
  have hsum : ∑ _x ∈ S, 2 ≤ ∑ x ∈ S, (nbr A S x).card := sum_le_sum hd
  rw [sum_const, smul_eq_mul, handshake ha] at hsum
  refine ⟨by omega,?_⟩
  intro x hx
  by_contra hne
  have hlt : ∑ _x ∈ S, 2 < ∑ x ∈ S, (nbr A S x).card :=
    sum_lt_sum hd ⟨x,hx,lt_of_le_of_ne (hd x hx) (Ne.symm hne)⟩
  rw [sum_const, smul_eq_mul, handshake ha] at hlt
  omega

lemma tight_cycle (ha : Simple A) (hi : ¬ Isolate A univ) (hn : ¬ Split A)
    (hm : (edges A).card ≤ n) (hs : S.Nonempty)
    (hd : ∀ x ∈ S, 2 ≤ (nbr A S x).card) :
    3 ≤ S.card ∧ ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty →
      ∃ x ∈ U, (nbr A U x).card < 2 := by
  have hdeg := (min_two ha hi hn hm hs hd).2
  constructor
  · obtain ⟨x,hx⟩ := hs
    have hl : nbr A S x ⊂ S := by
      refine ⟨filter_subset _ _,fun h => ?_⟩
      have := (mem_filter.mp (h hx)).2
      rw [ha.1] at this
      contradiction
    have hlt := card_lt_card hl
    rw [hdeg x hx] at hlt
    exact hlt
  intro U hu hne
  by_contra! h
  obtain ⟨heq,hde⟩ := min_two ha hi hn hm hne h
  have hv : (S \ U).Nonempty := sdiff_nonempty.mpr hu.2
  have hsub (x : Fin n) (hx : x ∈ U) : nbr A S x = nbr A U x := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (nbr_mono hu.1 x)
    rw [hdeg x (hu.1 hx),hde x hx]
  have hV (x : Fin n) (hx : x ∈ S \ U) : 2 ≤ (nbr A (S \ U) x).card := by
    refine (hd x (mem_sdiff.mp hx).1).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy,?_⟩,hxy⟩
    intro hy'
    have hx' : x ∈ nbr A S y := mem_filter.mpr
      ⟨(mem_sdiff.mp hx).1,(ha.2.1 _ _).trans hxy⟩
    rw [hsub _ hy'] at hx'
    exact (mem_sdiff.mp hx).2 (mem_filter.mp hx').1
  exact unique_tight ha hi hn hm hne hv heq.le (min_two ha hi hn hm hv hV).1.le
    (disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 hx)

end Peel
end GraphPolynomial
