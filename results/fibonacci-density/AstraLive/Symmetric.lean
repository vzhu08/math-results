import AstraLive.Sums

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

theorem flip_inj : Function.Injective (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
  fun a b e => (Prod.swap_swap a).symm.trans ((congrArg Prod.swap e).trans (Prod.swap_swap b))

theorem symmetric_image {E : Edges} {B : Values} (g : ℝ × ℝ → ℝ)
    (h : ∀ p ∈ E, p.1 ∈ B ∧ p.swap ∈ E ∧ g p.swap = g p) :
    2*(E.image g).card ≤ E.card + B.card := by
  let A := E.filter fun p => p.1 ≤ p.2
  let D := A.image Prod.swap
  have hA : E.image g ⊆ A.image g := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    rcases le_total p.1 p.2 with hl|hl
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hl⟩,rfl⟩
    exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨(h p hp).2.1,hl⟩,(h p hp).2.2⟩
  have hu : A ∪ D ⊆ E := by
    intro p hp
    rcases mem_union.mp hp with he|he
    · exact (mem_filter.mp he).1
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (h _ (mem_filter.mp hr).1).2.1
  have hd : A ∩ D ⊆ B.image (fun x => (x,x)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    obtain ⟨he,hl⟩ := mem_filter.mp hq
    have eq := le_antisymm hl (mem_filter.mp ha).2
    exact mem_image.mpr ⟨q.1,(h q he).1,Prod.ext eq rfl⟩
  have hD : D.card = A.card := card_image_of_injective _ flip_inj
  have hi := (card_le_card hd).trans card_image_le
  have hb := (card_le_card hA).trans card_image_le
  have hj := card_union_add_card_inter A D
  have hk := card_le_card hu
  omega

theorem mixed_loss {S B : Values} {z : ℝ → ℝ} (hz : ∀ x ∈ B, z x ∈ S) :
    2*(plus S B).card + (parallel B z).card ≤ 2*(S.card*B.card) + B.card := by
  let P := parallel B z
  let f (p : ℝ × ℝ) := (z p.1,p.2)
  let g (p : ℝ × ℝ) := p.1 + p.2
  have inj : Set.InjOn f ↑P := by
    rintro ⟨x,y⟩ h ⟨a,b⟩ k he
    obtain ⟨e,rfl⟩ := Prod.mk.inj he
    have h₁ : x-z x = y-z y := (mem_filter.mp h).2
    have h₂ : a-z a = y-z y := (mem_filter.mp k).2
    exact Prod.ext (by change z x = z a at e; dsimp; linarith) rfl
  have sub : P.image f ⊆ S ×ˢ B := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hq).1
    exact mem_product.mpr ⟨hz _ hx,hy⟩
  have h : 2*((P.image f).image g).card ≤ P.card + B.card := by
    rw [image_image]
    apply symmetric_image
    rintro ⟨x,y⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    refine ⟨hx,mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,he.symm⟩,?_⟩
    dsimp only [Function.comp_apply,f,g,Prod.fst_swap,Prod.snd_swap]
    change x-z x = y-z y at he
    linarith
  let R := (S ×ˢ B) \ P.image f
  have cover : plus S B ⊆ (P.image f).image g ∪ R.image g := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    by_cases he : p ∈ P.image f
    · exact mem_union_left _ (mem_image_of_mem g he)
    exact mem_union_right _ (mem_image_of_mem g (mem_sdiff.mpr ⟨hp,he⟩))
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hr := card_image_le (s := R) (f := g)
  have he : R.card + P.card = S.card * B.card := by
    unfold R
    rw [card_sdiff_of_subset sub,card_image_iff.mpr inj,card_product]
    have := card_le_card sub
    rw [card_image_iff.mpr inj,card_product] at this
    omega
  change _ + P.card ≤ _
  omega

end
end FibSums.Charge
