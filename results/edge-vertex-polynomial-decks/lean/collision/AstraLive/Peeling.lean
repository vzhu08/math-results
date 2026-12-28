import AstraLive.Leaf
import AstraLive.Incidence

open Finset
noncomputable section
namespace GraphPolynomial.Peel

variable {n : ℕ} {A : Mat n} {S T : Finset (Fin n)} {x y : Fin n} {e f : Pair n}

/-- Deleting an edge outside the induced subgraph preserves the principal determinant. -/
lemma val_del_out {n : ℕ} {A : Mat n} {S : Finset (Fin n)} {e : Pair n}
    (h : ¬ ends e ⊆ S) : val (del A e) S = val A S := by
  unfold val
  congr 1
  ext i j
  simp only [core, Matrix.of_apply]
  by_cases hp : i ∈ S ∧ j ∈ S
  · have hn : ¬ ((i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1)) := by
      intro he
      apply h
      rw [ends_sub]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hp.symm
    simp [hp, del, hn]
  · simp [hp]

private lemma del_simple (ha : Simple A) (e : Pair n) : Simple (del A e) := by
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp [del, ha.1]
  · have hh : ((i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1)) ↔
        ((j = e.1 ∧ i = e.2) ∨ (j = e.2 ∧ i = e.1)) :=
      ⟨fun h => h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm),
       fun h => h.elim (fun p => Or.inr p.symm) (fun p => Or.inl p.symm)⟩
    simp only [del, Matrix.of_apply, hh, ha.2.1 i j]
  · simp only [del, Matrix.of_apply]
    split
    · exact Or.inl rfl
    · exact ha.2.2 i j

private lemma within_mono (A : Mat n) (h : T ⊆ S) : within A T ⊆ within A S := by
  intro e he
  obtain ⟨he, ht⟩ := within_iff.mp he
  exact within_iff.mpr ⟨he, ht.trans h⟩

private lemma leaf_del_zero (ha : Simple A) (hx : x ∈ S) (hl : nbr A S x = {y})
    (hxy : x ≠ y) (hf : ends f = {x,y}) : val (del A f) S = 0 := by
  apply val_isolate (del_simple ha f)
  refine ⟨x, hx, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro z hz
  obtain ⟨hz, hadj⟩ := mem_filter.mp hz
  simp only [del, Matrix.of_apply] at hadj
  split at hadj
  · contradiction
  · rename_i h
    have hy : z ∈ nbr A S x := mem_filter.mpr ⟨hz,hadj⟩
    rw [hl, mem_singleton] at hy
    subst z
    have h₁ : x ∈ ends f := by rw [hf]; simp
    have h₂ : y ∈ ends f := by rw [hf]; simp
    rw [in_ends] at h₁ h₂
    omega

private lemma leaf_avoid (ha : Simple A) (hl : nbr A S x = {y})
    (hf : f ∈ edges A) (hfxy : ends f = {x,y}) (he : e ∈ within A S)
    (hne : e ≠ f) : x ∉ ends e := by
  intro hh
  obtain ⟨z, hz, het⟩ := at_end ha he hh
  rw [hl, mem_singleton] at hz
  exact hne (ends_eq (within_iff.mp he).1 hf (by rw [het, hz, hfxy]))

private lemma leaf_del_step (ha : Simple A) (hx : x ∈ S) (hl : nbr A S x = {y})
    (h : x ∉ ends e) : val (del A e) S = -val (del A e) (S \ {x,y}) := by
  apply val_leaf (del_simple ha e) hx
  have h₁ : x ≠ e.1 := fun hh => h (in_ends.mpr (Or.inl hh))
  have h₂ : x ≠ e.2 := fun hh => h (in_ends.mpr (Or.inr hh))
  simpa [nbr, del, h₁, h₂] using hl

private lemma nbr_sdiff (A : Mat n) (S T : Finset (Fin n)) (x : Fin n) :
    nbr A (S \ T) x = nbr A S x \ T := by
  ext i
  simp only [nbr, mem_sdiff, mem_filter, and_right_comm]

private lemma leaf_pin_step (ha : Simple A) (hx : x ∈ S) (hl : nbr A S x = {y})
    (he : e ∈ within A S) (h : x ∉ ends e) :
    val A (S \ ends e) = if e ∈ within A (S \ {x,y})
      then -val A ((S \ {x,y}) \ ends e) else 0 := by
  have hx' := mem_sdiff.mpr ⟨hx, h⟩
  by_cases hy : y ∈ ends e
  · have he' : e ∉ within A (S \ {x,y}) := by
      intro hh
      exact (mem_sdiff.mp ((within_iff.mp hh).2 hy)).2 (by simp)
    rw [ite_eq_right he']
    apply val_isolate ha
    refine ⟨x, hx', ?_⟩
    rw [nbr_sdiff, hl]
    ext i
    simp only [mem_sdiff, mem_singleton, notMem_empty, iff_false]
    exact fun hh => hh.2 (hh.1.symm ▸ hy)
  · have he' : e ∈ within A (S \ {x,y}) := by
      obtain ⟨hee,hes⟩ := within_iff.mp he
      refine within_iff.mpr ⟨hee, fun i hi => mem_sdiff.mpr ⟨hes hi, ?_⟩⟩
      simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl)
      · exact h hi
      · exact hy hi
    have hl' : nbr A (S \ ends e) x = {y} := by
      rw [nbr_sdiff, hl]
      ext i
      simp only [mem_sdiff, mem_singleton]
      exact ⟨And.left, fun hi => ⟨hi, hi.symm ▸ hy⟩⟩
    have hcomm : (S \ ends e) \ {x,y} = (S \ {x,y}) \ ends e := by
      ext i
      simp only [mem_sdiff, and_right_comm]
    rw [ite_eq_left he', val_leaf ha hx' hl', hcomm]

private lemma extend_hit {F : Finset (Pair n)} {R : Finset (Fin n)}
    (hF : F ⊆ within A (S \ ends f)) (hR : R ⊆ S \ ends f)
    (h : ∀ i ∈ S \ ends f, (hit F i).card = if i ∈ R then 0 else 1) :
    ∀ i ∈ S, (hit (insert f F) i).card = if i ∈ R then 0 else 1 := by
  intro i hi
  unfold hit
  rw [filter_insert]
  by_cases hif : i ∈ ends f
  · have hnot : i ∉ R := fun hir => (mem_sdiff.mp (hR hir)).2 hif
    have hnone : hit F i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hee, hei⟩ := mem_filter.mp he
      exact (mem_sdiff.mp ((within_iff.mp (hF hee)).2 hei)).2 hif
    rw [ite_eq_left hif, ite_eq_right hnot]
    unfold hit at hnone
    rw [hnone, insert_empty_eq, card_singleton]
  · rw [ite_eq_right hif]
    exact h i (mem_sdiff.mpr ⟨hi,hif⟩)

/-- Remove leaf pairs until an isolate appears or every remaining degree is at least two.
The removed edges form a matching and determine the signs of the card determinants. -/
theorem peel {n : ℕ} {A : Mat n} (ha : Simple A) (S : Finset (Fin n)) :
    ∃ (R : Finset (Fin n)) (F : Finset (Pair n)), R ⊆ S ∧ F ⊆ within A S ∧
      (R = ∅ ∨ Isolate A R ∨ ∀ x ∈ R, 2 ≤ (nbr A R x).card) ∧
      S.card = 2 * F.card + R.card ∧
      (∀ x ∈ S, (hit F x).card = if x ∈ R then 0 else 1) ∧
      val A S = (-1 : ℤ)^F.card * val A R ∧
      ∀ e ∈ within A S,
        (val (del A e) S = if e ∈ F then 0 else (-1 : ℤ)^F.card * val (del A e) R) ∧
        (val A (S \ ends e) = if e ∈ F then -val A S
          else if e ∈ within A R then (-1 : ℤ)^F.card * val A (R \ ends e) else 0) := by
  refine Finset.strongInductionOn S ?_
  intro S ih
  by_cases hstop : Isolate A S ∨ ∀ x ∈ S, 2 ≤ (nbr A S x).card
  · refine ⟨S, ∅, Subset.rfl, empty_subset _, Or.inr hstop, by simp, ?_, by simp, ?_⟩
    · intro i hi
      simp [hit, hi]
    · intro e he
      simp only [notMem_empty, he, ↓reduceIte, card_empty, pow_zero, one_mul, and_self]
  push Not at hstop
  obtain ⟨hn, x, hx, hxdeg⟩ := hstop
  have hdeg : (nbr A S x).card ≠ 0 :=
    fun h0 => hn ⟨x,hx,card_eq_zero.mp h0⟩
  obtain ⟨y, hl⟩ := card_eq_one.mp (show (nbr A S x).card = 1 by omega)
  have hyn : y ∈ nbr A S x := by rw [hl]; simp
  obtain ⟨hy, hadj⟩ := mem_filter.mp hyn
  have hxy : x ≠ y := by
    rintro rfl
    rw [ha.1] at hadj
    contradiction
  obtain ⟨f, hf, hfxy⟩ := edge_of_adj ha hadj
  have hsub : ({x,y} : Finset (Fin n)) ⊆ S := by simp [insert_subset_iff, hx, hy]
  have hfw : f ∈ within A S := within_iff.mpr ⟨hf, by rw [hfxy]; exact hsub⟩
  let U := S \ {x,y}
  have hU : U ⊆ S := sdiff_subset
  have hxu : x ∉ U := by simp [U]
  have hsize : U.card + 2 = S.card := by
    simpa only [card_pair hxy] using card_sdiff_add_card_eq_card hsub
  obtain ⟨R,F,hR,hF,hstop,hcard,hhit,hv,hcases⟩ :=
    ih U ((ssubset_iff_of_subset hU).mpr ⟨x,hx,hxu⟩)
  have hnew : f ∉ F := by
    intro hm
    exact hxu ((within_iff.mp (hF hm)).2 (by rw [hfxy]; simp))
  have hleaf : val A S = -val A U := val_leaf ha hx hl
  refine ⟨R, insert f F, hR.trans hU,
    insert_subset_iff.mpr ⟨hfw, hF.trans (within_mono A hU)⟩, hstop, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnew]
    omega
  · have hh := extend_hit (S := S) (A := A) (F := F) (f := f) (R := R)
    rw [hfxy] at hh
    exact hh hF hR hhit
  · rw [hleaf, hv, card_insert_of_notMem hnew, pow_succ]
    ring
  intro e he
  by_cases hef : e = f
  · subst e
    simp only [mem_insert_self, ↓reduceIte, leaf_del_zero ha hx hl hxy hfxy]
    rw [hfxy, hleaf, neg_neg]
    exact ⟨trivial, rfl⟩
  -- Every other edge leaves x untouched. If it removes y, pinning isolates x.
  have hav := leaf_avoid ha hl hf hfxy he hef
  have hdel : val (del A e) S = -val (del A e) U := leaf_del_step ha hx hl hav
  have hpin : val A (S \ ends e) = if e ∈ within A U
      then -val A (U \ ends e) else 0 := leaf_pin_step ha hx hl he hav
  rw [hdel, hpin, card_insert_of_notMem hnew, pow_succ]
  simp only [mem_insert, hef, false_or]
  by_cases hu : e ∈ within A U
  · obtain ⟨hd,hp⟩ := hcases e hu
    rw [ite_eq_left hu, hd, hp]
    by_cases hmem : e ∈ F
    · simp only [hmem, ↓reduceIte, hleaf, neg_zero, neg_neg, and_self]
    · simp only [hmem, ↓reduceIte]
      constructor
      · ring
      · split <;> ring
  · have hmem : e ∉ F := fun h => hu (hF h)
    have hr : e ∉ within A R := fun h => hu (within_mono A hR h)
    have hne : ¬ ends e ⊆ U := fun h => hu (within_iff.mpr ⟨(within_iff.mp he).1,h⟩)
    have hnr : ¬ ends e ⊆ R := fun h => hne (h.trans hR)
    simp only [hu, hmem, hr, ↓reduceIte, val_del_out hne, val_del_out hnr, hv, and_true]
    ring

end GraphPolynomial.Peel
