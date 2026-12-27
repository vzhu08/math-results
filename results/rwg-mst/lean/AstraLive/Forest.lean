import AstraLive.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

private theorem block_le_closed {S : Finset (Edge n)} {A D : Finset (Fin n)} {v : Fin n}
    (hA : isBlock S A) (hv : v ∈ A) (hD : isClosed S D) (hd : v ∈ D) : A ⊆ D := by
  have he : A ∩ D = A := hA.2.2 _ inter_subset_left
    ⟨v, mem_inter.mpr ⟨hv, hd⟩⟩ (fun e he => by
      simp only [mem_inter, hA.2.1 e he, hD e he])
  exact fun _ ha => (mem_inter.mp (he.symm ▸ ha)).2

/-- Each vertex belongs to the least closed set containing it. -/
theorem unique_block (S : Finset (Edge n)) (v : Fin n) :
    ∃! A, A ∈ blocks S ∧ v ∈ A := by
  let A := univ.filter fun u : Fin n =>
    ∀ D, isClosed S D → v ∈ D → u ∈ D
  have mem (u : Fin n) : u ∈ A ↔ ∀ D, isClosed S D → v ∈ D → u ∈ D := by simp [A]
  have hv : v ∈ A := (mem v).2 fun _ _ h => h
  have hc : isClosed S A := by
    intro e he
    rw [mem, mem]
    exact ⟨fun h D hd hD => (hd e he).1 (h D hd hD),
      fun h D hd hD => (hd e he).2 (h D hd hD)⟩
  refine ⟨A, ⟨mem_blocks.2 ⟨⟨v, hv⟩, hc, ?_⟩, hv⟩, ?_⟩
  · intro B hb hB hcB
    have hvB : v ∈ B := by
      by_contra h
      obtain ⟨u, hu⟩ := hB
      have hc' : isClosed S Bᶜ := fun e he => by simp only [mem_compl, hcB e he]
      exact mem_compl.mp ((mem u).1 (hb hu) _ hc' (mem_compl.mpr h)) hu
    exact Subset.antisymm hb (fun u hu => (mem u).1 hu _ hcB hvB)
  · rintro B ⟨hb, hvB⟩
    have hB := mem_blocks.1 hb
    exact Subset.antisymm (block_le_closed hB hvB hc hv) (fun u hu => (mem u).1 hu _ hB.2.1 hvB)

private theorem block_eq {S : Finset (Edge n)} {A B : Finset (Fin n)} {v : Fin n}
    (hA : isBlock S A) (ha : v ∈ A) (hB : isBlock S B) (hb : v ∈ B) : A = B :=
  (unique_block S v).unique ⟨mem_blocks.2 hA, ha⟩ ⟨mem_blocks.2 hB, hb⟩

private theorem extend_block {S T : Finset (Edge n)} {A : Finset (Fin n)}
    (hST : S ⊆ T) (hA : isBlock S A) (hC : isClosed T A) : isBlock T A :=
  ⟨hA.1, hC, fun B hb hB hc => hA.2.2 B hb hB (fun e he => hc e (hST he))⟩

private theorem closed_insert (S : Finset (Edge n)) (e : Edge n) (A : Finset (Fin n)) :
    isClosed (insert e S) A ↔ isClosed S A ∧ (e.val.1 ∈ A ↔ e.val.2 ∈ A) := by
  simp [isClosed, and_comm]

/-- An edge between two blocks replaces just those blocks by their union. -/
private theorem merge {S : Finset (Edge n)} {e : Edge n} {A B : Finset (Fin n)}
    (hA : isBlock S A) (ha : e.val.1 ∈ A) (hB : isBlock S B) (hb : e.val.2 ∈ B)
    (hne : A ≠ B) :
    (blocks S).card = (blocks (insert e S)).card + 1 := by
  have hU : isBlock (insert e S) (A ∪ B) := by
    refine ⟨⟨_, mem_union_left _ ha⟩, (closed_insert ..).2 ⟨?_, ?_⟩, ?_⟩
    · intro f hf
      simp only [mem_union, hA.2.1 f hf, hB.2.1 f hf]
    · exact iff_of_true (mem_union_left _ ha) (mem_union_right _ hb)
    · rintro D hd ⟨v, hv⟩ hc
      obtain ⟨hcS, hi⟩ := (closed_insert ..).1 hc
      have hl : e.val.1 ∈ D := by
        rcases mem_union.mp (hd hv) with h | h
        · exact block_le_closed hA h hcS hv ha
        · exact hi.2 (block_le_closed hB h hcS hv hb)
      exact Subset.antisymm hd (union_subset
        (block_le_closed hA ha hcS hl) (block_le_closed hB hb hcS (hi.1 hl)))
  have stay {C} (hc : isBlock S C) (hca : C ≠ A) (hcb : C ≠ B) :
      isBlock (insert e S) C := by
    refine extend_block (subset_insert _ _) hc ((closed_insert ..).2 ⟨hc.2.1, ?_⟩)
    exact iff_of_false (fun h => hca (block_eq hc h hA ha))
      (fun h => hcb (block_eq hc h hB hb))
  have heq : blocks (insert e S) = insert (A ∪ B) (((blocks S).erase A).erase B) := by
    ext D
    simp only [mem_insert, mem_erase, mem_blocks]
    constructor
    · intro hd
      by_cases h : D = A ∪ B
      · exact Or.inl h
      obtain ⟨v, hv⟩ := hd.1
      obtain ⟨C, ⟨hc, hv'⟩, _⟩ := unique_block S v
      have hca : C ≠ A := fun hev => h (block_eq hd hv hU (mem_union_left _ (hev ▸ hv')))
      have hcb : C ≠ B := fun hev => h (block_eq hd hv hU (mem_union_right _ (hev ▸ hv')))
      have hc' := mem_blocks.1 hc
      rw [block_eq hd hv (stay hc' hca hcb) hv']
      exact Or.inr ⟨hcb, hca, hc'⟩
    · rintro (rfl | ⟨hb', ha', h⟩)
      · exact hU
      · exact stay h ha' hb'
  have hu : A ∪ B ∉ ((blocks S).erase A).erase B := by
    intro h
    have hu' := mem_blocks.1 (mem_erase.mp (mem_erase.mp h).2).2
    exact hne ((block_eq hA ha hu' (mem_union_left _ ha)).trans
      (block_eq hu' (mem_union_right _ hb) hB hb))
  have h₁ := mem_blocks.2 hA
  have h₂ : B ∈ (blocks S).erase A := mem_erase.mpr ⟨Ne.symm hne, mem_blocks.2 hB⟩
  rw [heq, card_insert_of_notMem hu, card_erase_add_one h₂, card_erase_add_one h₁]

private theorem step_edges (S : Finset (Edge n)) (e : Edge n) :
    (∀ D, isClosed S D ↔ isClosed (insert e S) D) ∨
      (blocks S).card = (blocks (insert e S)).card + 1 := by
  obtain ⟨A, ⟨hA, ha⟩, _⟩ := unique_block S e.val.1
  obtain ⟨B, ⟨hB, hb⟩, _⟩ := unique_block S e.val.2
  have h := mem_blocks.1 hA
  by_cases heq : A = B
  · subst B
    left
    intro D
    rw [closed_insert]
    exact ⟨fun hd => ⟨hd, fun h' => block_le_closed h ha hd h' hb,
      fun h' => block_le_closed h hb hd h' ha⟩, And.left⟩
  exact Or.inr (merge h ha (mem_blocks.1 hB) hb heq)

private theorem blocks_congr {S T : Finset (Edge n)}
    (h : ∀ D, isClosed S D ↔ isClosed T D) : blocks S = blocks T := by
  ext A
  simp only [mem_blocks, isBlock, h]

private theorem closed_union (S T : Finset (Edge n)) (D : Finset (Fin n)) :
    isClosed (S ∪ T) D ↔ isClosed S D ∧ isClosed T D := by
  constructor
  · intro h
    exact ⟨fun e he => h e (mem_union_left _ he), fun e he => h e (mem_union_right _ he)⟩
  · rintro ⟨hs, ht⟩ e he
    exact (mem_union.mp he).elim (hs e) (ht e)

/-- Keep exactly the edges that decrease the number of blocks. -/
private theorem extend_edges (S T : Finset (Edge n)) :
    ∃ U ⊆ T, (∀ D, isClosed (S ∪ U) D ↔ isClosed (S ∪ T) D) ∧
      U.card + (blocks (S ∪ T)).card = (blocks S).card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, fun _ => Iff.rfl, by simp⟩
  | @insert e T he ih =>
    obtain ⟨U, hu, hc, hr⟩ := ih
    rw [union_insert]
    rcases step_edges (S ∪ T) e with h | h
    · refine ⟨U, Subset.trans hu (subset_insert _ _), fun D => (hc D).trans (h D), ?_⟩
      rwa [← blocks_congr h]
    · refine ⟨insert e U, insert_subset_insert e hu, ?_, ?_⟩
      · intro D
        rw [union_insert, closed_insert, closed_insert, hc]
      · rw [card_insert_of_notMem (fun h => he (hu h))]
        omega

private theorem empty_count : (blocks (∅ : Finset (Edge n))).card = n := by
  have hs (v : Fin n) : isBlock (∅ : Finset (Edge n)) {v} := by
    refine ⟨singleton_nonempty _, fun _ h => (notMem_empty _ h).elim, ?_⟩
    rintro B hb ⟨u, hu⟩ _
    have hv := mem_singleton.mp (hb hu)
    subst u
    exact Subset.antisymm hb (singleton_subset_iff.mpr hu)
  have he : blocks (∅ : Finset (Edge n)) = univ.image (fun v : Fin n => ({v} : Finset (Fin n))) := by
    ext A
    rw [mem_blocks, mem_image]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := h.1
      exact ⟨v, mem_univ _, block_eq (hs v) (mem_singleton_self v) h hv⟩
    · rintro ⟨v, _, rfl⟩
      exact hs v
  rw [he, card_image_of_injective _ (by intro x y h; simpa using h)]
  simp

private theorem spans_iff_closed (S : Finset (Edge n)) :
    spans S ↔ ∀ D, isClosed S D → D.Nonempty → D = univ := by
  constructor
  · intro h D hc hd
    by_contra hn
    obtain ⟨e, he, ha | ha⟩ := h D hd hn
    · exact ha.2 ((hc e he).1 ha.1)
    · exact ha.2 ((hc e he).2 ha.1)
  · intro h D hd hn
    by_contra hs
    apply hn
    refine h D (fun e he => ⟨fun h₁ => ?_, fun h₂ => ?_⟩) hd
    · by_contra h₂
      exact hs ⟨e, he, Or.inl ⟨h₁, h₂⟩⟩
    · by_contra h₁
      exact hs ⟨e, he, Or.inr ⟨h₂, h₁⟩⟩

private theorem spans_count {S : Finset (Edge n)} (hn : 0 < n) (hs : spans S) :
    (blocks S).card = 1 := by
  have he : blocks S = {univ} := by
    ext D
    rw [mem_blocks, mem_singleton]
    constructor
    · exact fun h => (spans_iff_closed S).1 hs D h.2.1 h.1
    · rintro rfl
      exact ⟨⟨⟨0, hn⟩, mem_univ _⟩, fun _ _ => iff_of_true (mem_univ _) (mem_univ _),
        fun B _ hB hc => (spans_iff_closed S).1 hs B hc hB⟩
  rw [he, card_singleton]

/-- After processing a weight level, the selected edges preserve every cut.
For each earlier threshold the number of heavier selected edges is precisely the
number of blocks lost since that threshold. -/
private theorem greedy (w : Sample n K) (t : ℕ) :
    ∃ F ⊆ seen w t, (∀ D, isClosed F D ↔ isClosed (seen w t) D) ∧
      F.card + (blocks (seen w t)).card = n ∧
      ∀ i ≤ t, (F.filter (fun e => i < (w e).val)).card +
        (blocks (seen w t)).card = (blocks (seen w i)).card := by
  induction t with
  | zero =>
    have h0 : seen w 0 = ∅ := by
      apply filter_eq_empty_iff.2
      intro e _
      omega
    refine ⟨∅, empty_subset _, by simp [h0], by simp [h0, empty_count], ?_⟩
    intro i hi
    simp [Nat.eq_zero_of_le_zero hi]
  | succ t ih =>
    obtain ⟨F, hf, hc, hr, hi⟩ := ih
    let T := seen w (t+1) \ seen w t
    have ht : seen w t ⊆ seen w (t+1) := by
      intro e he
      obtain ⟨hu, hn, hle⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hu, hn, Nat.le_succ_of_le hle⟩
    have hst : seen w t ∪ T = seen w (t+1) := union_sdiff_of_subset ht
    obtain ⟨U, hu, hcl, hcard⟩ := extend_edges F T
    have hft (D) : isClosed (F ∪ T) D ↔ isClosed (seen w (t+1)) D := by
      rw [← hst, closed_union, closed_union, hc]
    rw [blocks_congr hft, blocks_congr hc] at hcard
    have hd : Disjoint F U :=
      disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hu he')).2 (hf he)
    have hu' (e) (he : e ∈ U) : t < (w e).val := by
      have hs := mem_sdiff.mp (hu he)
      exact Nat.lt_of_not_le (fun h => hs.2
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs.1).2.1, h⟩))
    have hsub : F ∪ U ⊆ seen w (t+1) := union_subset (Subset.trans hf ht)
      (fun _ he => (mem_sdiff.mp (hu he)).1)
    refine ⟨F ∪ U, hsub, fun D => (hcl D).trans (hft D), ?_, ?_⟩
    · rw [card_union_of_disjoint hd]
      omega
    · intro i hle
      by_cases h : i ≤ t
      · have hu'' : U.filter (fun e => i < (w e).val) = U :=
          filter_eq_self.mpr (fun e he => Nat.lt_of_le_of_lt h (hu' e he))
        have hd' : Disjoint (F.filter (fun e => i < (w e).val)) U :=
          Disjoint.mono_left (filter_subset _ _) hd
        rw [filter_union, hu'', card_union_of_disjoint hd', Nat.add_assoc, hcard, hi i h]
      · have h' : i = t+1 := by omega
        subst i
        have he : (F ∪ U).filter (fun e => t+1 < (w e).val) = ∅ :=
          filter_eq_empty_iff.2 (fun _ h => Nat.not_lt.mpr (mem_filter.mp (hsub h)).2.2)
        simp [he]

private theorem sum_slices (w : Sample n K) (S : Finset (Edge n)) :
    (∑ e ∈ S, (w e).val) =
      ∑ i ∈ range K, (S.filter (fun e => i < (w e).val)).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  have he : (range K).filter (fun i => i < (w e).val) = range (w e).val := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ (w e).isLt), h⟩⟩
  rw [sum_boole, he, card_range, Nat.cast_id]

/-- Adding the heavier edges of any spanning tree to a threshold graph connects it. -/
private theorem slice_bound (w : Sample n K) (hn : 0 < n) {S : Finset (Edge n)}
    (hs : S ⊆ present w) (hspan : spans S) (i : ℕ) :
    (blocks (seen w i)).card - 1 ≤ (S.filter (fun e => i < (w e).val)).card := by
  let T := S.filter (fun e => i < (w e).val)
  have hsub : S ⊆ seen w i ∪ T := by
    intro e he
    rcases Nat.lt_or_ge i (w e).val with h | h
    · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hs he)).2, h⟩)
  have hc : spans (seen w i ∪ T) := by
    intro D hd hD
    obtain ⟨e, he, h⟩ := hspan D hd hD
    exact ⟨e, hsub he, h⟩
  obtain ⟨U, hu, _, hr⟩ := extend_edges (seen w i) T
  rw [spans_count hn hc] at hr
  rw [← hr, Nat.add_sub_cancel]
  exact card_le_card hu

private theorem min_value {s : Set ℕ} {m : ℕ}
    (hm : m ∈ s) (hle : ∀ v ∈ s, m ≤ v) : sInf s = m :=
  le_antisymm (Nat.sInf_le hm) (hle _ (Nat.sInf_mem ⟨m, hm⟩))

/-- The minimum spanning tree cost as a sum over integer weight thresholds. -/
theorem kruskal (w : Sample n K) (hn : 0 < n) (hw : spans (present w)) :
    (treeCost w : ℝ) = ∑ t ∈ range K, (((blocks (seen w t)).card : ℝ) - 1) := by
  have hcost : treeCost w = ∑ t ∈ range K, ((blocks (seen w t)).card - 1) := by
    unfold treeCost
    apply min_value
    · obtain ⟨F, hf, hc, hr, hi⟩ := greedy w K
      rw [seen_final] at hf hc hr hi
      rw [spans_count hn hw] at hr hi
      have hspan : spans F := (spans_iff_closed _).2 fun D hd =>
        (spans_iff_closed _).1 hw D ((hc D).1 hd)
      refine ⟨F, hf, by omega, hspan, ?_⟩
      rw [sum_slices]
      refine sum_congr rfl ?_
      intro i him
      rw [← hi i (Nat.le_of_lt (mem_range.mp him)), Nat.add_sub_cancel]
    · rintro _ ⟨S, hs, _, hspan, rfl⟩
      rw [sum_slices]
      exact sum_le_sum fun i _ => slice_bound w hn hs hspan i
  rw [hcost, Nat.cast_sum]
  refine sum_congr rfl ?_
  intro t _
  obtain ⟨A, ⟨ha, _⟩, _⟩ := unique_block (seen w t) ⟨0, hn⟩
  have hp : 1 ≤ (blocks (seen w t)).card := card_pos.mpr ⟨A, ha⟩
  rw [Nat.cast_sub hp, Nat.cast_one]

end RwgMst
