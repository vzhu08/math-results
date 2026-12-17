import AstraLive.Shifts

namespace FibSums.Gap

open Finset Lacunary Charge
open scoped Classical
noncomputable section

theorem union_diff (S B : Values) :
    (diff S S).card + 2*(diff S B).card ≤
      (diff (S ∪ B) (S ∪ B)).card + (both S B).card + 2*(diff S B ∩ diff S S).card := by
  let C := diff S S
  let D := diff S B
  let R := diff B S
  have flip {A T : Values} {x : ℝ} (h : x ∈ diff A T) : -x ∈ diff T A := by
    obtain ⟨⟨a,t⟩,hm,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨(t,a),mem_product.mpr (mem_product.mp hm).symm,by simp⟩
  have bd : (R ∩ C).card ≤ (D ∩ C).card := by
    exact card_le_card_of_injOn Neg.neg (fun _ h =>
      mem_inter.mpr ⟨flip (mem_inter.mp h).1,flip (mem_inter.mp h).2⟩) neg_injective.injOn
  have le : D.card ≤ R.card :=
    card_le_card_of_injOn Neg.neg (fun _ h => flip h) neg_injective.injOn
  have cover : D ∪ R ∪ C ⊆ diff (S ∪ B) (S ∪ B) := by
    have mono {A T : Values} (ha : A ⊆ S ∪ B) (ht : T ⊆ S ∪ B) :
        diff A T ⊆ diff (S ∪ B) (S ∪ B) :=
      image_mono _ (product_subset_product ha ht)
    exact union_subset (union_subset (mono subset_union_left subset_union_right)
      (mono subset_union_right subset_union_left)) (mono subset_union_left subset_union_left)
  have bi := card_union_le (D ∩ C) (R ∩ C)
  rw [← union_inter_distrib_right] at bi
  have h₁ := card_union_add_card_inter D R
  have h₂ := card_union_add_card_inter (D ∪ R) C
  have h₃ := card_le_card cover
  change C.card + 2*D.card ≤ _ + (D ∩ R).card + 2*(D ∩ C).card
  omega

theorem union_sum (S B : Values) :
    2*(plus (S ∪ B) (S ∪ B)).card + (repeated S B).card ≤
      S.card^2 + S.card + B.card^2 + B.card + 2*(plus S B).card := by
  let f : ℝ × ℝ → ℝ := fun p => p.1+p.2
  let E := (B ×ˢ B) \ repeated S B
  have hs : 2*(plus S S).card ≤ S.card * S.card + S.card := by
    rw [← card_product]
    exact symmetric_image f fun _ h =>
      ⟨(mem_product.mp h).1,mem_product.mpr (mem_product.mp h).symm,add_comm _ _⟩
  have he : 2*(E.image f).card ≤ E.card + B.card := by
    apply symmetric_image
    rintro ⟨x,y⟩ h
    obtain ⟨hb,hn⟩ := mem_sdiff.mp h
    refine ⟨(mem_product.mp hb).1,mem_sdiff.mpr ⟨mem_product.mpr (mem_product.mp hb).symm,?_⟩,
      add_comm _ _⟩
    intro h'
    obtain ⟨_,hne,ha⟩ := mem_filter.mp h'
    exact hn (mem_filter.mpr ⟨hb,hne.symm,by rwa [add_comm]⟩)
  have sub : repeated S B ⊆ B ×ˢ B := filter_subset _ _
  have hc : E.card + (repeated S B).card = B.card * B.card := by
    unfold E
    rw [card_sdiff_of_subset sub,Nat.sub_add_cancel (card_le_card sub),card_product]
  have h : plus (S ∪ B) (S ∪ B) ⊆ plus S S ∪ plus S B ∪ E.image f := by
    intro v hv
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨a,b⟩,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(y,x),mem_product.mpr ⟨b,a⟩,add_comm _ _⟩))
    by_cases h' : (x,y) ∈ repeated S B
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mp h').2.2)
    exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_sdiff.mpr ⟨mem_product.mpr ⟨a,b⟩,h'⟩,rfl⟩)
  have hb := (card_le_card h).trans (card_union_le _ _)
  have h₁ := card_union_le (plus S S) (plus S B)
  rw [sq,sq]
  omega

end
end FibSums.Gap
