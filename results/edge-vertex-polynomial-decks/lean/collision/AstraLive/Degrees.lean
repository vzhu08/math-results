import AstraLive.Incidence

open Finset
noncomputable section
namespace GraphPolynomial
namespace Peel
variable {n : ℕ} {A : Mat n} {S T : Finset (Fin n)} {x y : Fin n} {e f : Pair n}

lemma degrees (ha : Simple A) : ∑ x, deg A x = (edges A).card * 2 := by
  simpa only [all_edges, deg_eq ha] using (show ∑ x, (nbr A univ x).card =
    (within A univ).card * 2 from handshake ha univ)

lemma score_sum (F : Finset (Pair n)) (hF : F ⊆ within A S) :
    ∑ e ∈ F, score A e = ∑ x ∈ S, (hit F x).card * deg A x :=
  (incidences F hF (deg A)).symm

lemma total_eq (ha : Simple A) (hm : (edges A).card = n) :
    ∑ e ∈ edges A, score A e = 4 * n ↔ ∀ x, deg A x = 2 := by
  have h : ∑ e ∈ edges A, score A e = ∑ x, deg A x * deg A x :=
    score_sum _ (S := univ) (by rw [all_edges])
  rw [h]
  constructor
  · intro hs x
    by_contra hne
    have hsum : ∑ j, 4 * deg A j < ∑ j, (deg A j * deg A j + 4) := by
      refine sum_lt_sum (fun j _ => ?_) ⟨x,mem_univ _,?_⟩
      · nlinarith [sq_nonneg ((deg A j : ℤ) - 2)]
      · rcases lt_or_gt_of_ne hne with h|h <;> nlinarith
    rw [← mul_sum, degrees ha, hm, sum_add_distrib, hs, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · intro hd
    simp [hd, mul_comm]

lemma nbr_mono (h : S ⊆ T) (x : Fin n) : nbr A S x ⊆ nbr A T x :=
  fun _ hy => mem_filter.mpr ⟨h (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

lemma within_mono (h : S ⊆ T) : within A S ⊆ within A T :=
  fun _ he => within_iff.mpr ⟨(within_iff.mp he).1, (within_iff.mp he).2.trans h⟩

lemma edge_in (ha : Simple A) (hi : ¬ Isolate A univ) (hs : S.Nonempty)
    (h : ∀ e ∈ edges A, ends e ⊆ S ∨ ends e ⊆ Sᶜ) : (within A S).Nonempty := by
  obtain ⟨x,hx⟩ := hs
  have hne : (nbr A univ x).Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he => hi ⟨x,mem_univ _,he⟩)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨e,he,he'⟩ := edge_of_adj ha (mem_filter.mp hy).2
  refine ⟨e, within_iff.mpr ⟨he, (h e he).resolve_right ?_⟩⟩
  intro h'
  exact (mem_compl.mp (h' (show x ∈ ends e by rw [he']; simp))) hx

lemma cross (ha : Simple A) (hi : ¬ Isolate A univ) (hn : ¬ Split A)
    (hs : S.Nonempty) (ht : S ≠ univ) :
    ∃ x ∈ S, ∃ y ∉ S, A x y = 1 := by
  by_contra! h
  have hcut (e : Pair n) (he : e ∈ edges A) : ends e ⊆ S ∨ ends e ⊆ Sᶜ := by
    rw [ends_sub, ends_sub, mem_compl, mem_compl]
    have h₁ := (edge_iff.mp he).2
    have h₂ := (ha.2.1 e.2 e.1).trans h₁
    by_cases hx : e.1 ∈ S
    · exact Or.inl ⟨hx, by_contra fun hy => h _ hx _ hy h₁⟩
    · exact Or.inr ⟨hx, fun hy => h _ hy _ hx h₂⟩
  apply hn
  refine ⟨S, edge_in ha hi hs hcut, edge_in ha hi ?_ ?_, hcut⟩
  · by_contra he
    apply ht
    apply eq_univ_of_forall
    intro x
    exact Classical.byContradiction fun hx => he ⟨x,mem_compl.mpr hx⟩
  · intro e he
    rw [compl_compl]
    exact (hcut _ he).symm

lemma grow (ha : Simple A) (hx : x ∈ S) (hy : y ∉ S) (hxy : A x y = 1) :
    (within A S).card < (within A (insert y S)).card := by
  obtain ⟨e,he,h⟩ := edge_of_adj ha hxy
  apply card_lt_card
  refine ⟨within_mono (subset_insert _ _), ?_⟩
  intro hc
  have hm : e ∈ within A (insert y S) :=
    within_iff.mpr ⟨he,by rw [h]; simp [insert_subset_iff,hx]⟩
  exact hy ((within_iff.mp (hc hm)).2 (by rw [h]; simp))

lemma sparse {S : Finset (Fin n)} (ha : Simple A) (hi : ¬ Isolate A univ) (hn : ¬ Split A)
    (hm : (edges A).card ≤ n) (hs : S.Nonempty) : (within A S).card ≤ S.card := by
  by_cases ht : S = univ
  · rw [ht, all_edges, card_univ, Fintype.card_fin]; exact hm
  obtain ⟨x,hx,y,hy,hxy⟩ := cross ha hi hn hs ht
  have h := sparse ha hi hn hm (insert_nonempty y S)
  rw [card_insert_of_notMem hy] at h
  have := grow ha hx hy hxy
  omega
termination_by n - S.card
decreasing_by
  have h := card_le_univ (insert y S)
  rw [card_insert_of_notMem hy,Fintype.card_fin] at h
  rw [card_insert_of_notMem hy]
  omega

end Peel
end GraphPolynomial
