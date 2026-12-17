import AstraLive.Equal

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ} {I : Tag} {B : Values}

def bad (u : ℕ → ℝ) (K : ℕ) (I : Tag) (B : Values) (a : ℝ → ℕ) :=
  let M := misses B (tag u K I) a
  hits B id (close u K) ∪ M ∪ M.image Prod.swap ∪ same u I B a

private theorem near (K : ℕ) (u : ℕ → ℝ) (i j : ℕ) (hi : i < j+K) (hj : j < i+K) :
    u i + u j ∈ close u K := by
  rcases le_total i j with h|h
  · exact ⟨i,j,h,hj,Or.inl (add_comm _ _)⟩
  exact ⟨j,i,h,hi,Or.inl rfl⟩

private theorem clean (p : Scale q) (hu : Growth u q) (a : ℝ → ℕ)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) {x y : ℝ} (hx : x ∈ B) (hy : y ∈ B)
    (he : u i + u j = x+y) (h : (x,y) ∉ bad u p.K I B a) :
    a x = i ∨ (a x = j ∧ a y = i) := by
  let M := misses B (tag u p.K I) a
  have hfar : i+p.K ≤ j ∨ j+p.K ≤ i := by
    by_contra! hh
    have hr : x+y ∈ close u p.K := he ▸ near p.K u _ _ hh.2 hh.1
    exact h (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hr⟩))))
  have key : tag u p.K I (x+y) = {i,j} := by rw [← he]; exact decode' p hu hi hj hfar
  have left : a x ∈ ({i,j} : Tag) := by
    rw [← key]
    by_contra hm
    have hM : (x,y) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by simp [key],hm⟩
    exact h (mem_union_left _ (mem_union_left _ (mem_union_right _ hM)))
  have right : a y ∈ ({i,j} : Tag) := by
    have key' : tag u p.K I (y+x) = {i,j} := by rw [add_comm]; exact key
    rw [← key']
    by_contra hm
    have hM : (y,x) ∈ M := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by simp [key'],hm⟩
    exact h (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y,x),hM,rfl⟩)))
  simp only [mem_insert,mem_singleton] at left right
  rcases left with h₁|h₁
  · exact Or.inl h₁
  rcases right with h₂|h₂
  · exact Or.inr ⟨h₁,h₂⟩
  exfalso
  exact h (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩,mem_filter.mpr ⟨hy,h₂⟩⟩,i,
      (add_comm _ _).trans he⟩⟩))

theorem overlap (p : Scale q) (hu : Growth u q) (a : ℝ → ℕ) (I : Tag) (B : Values) :
    (both (I.image u) B).card ≤ B.card + (opposite B (u ∘ a)).card +
      2*p.L*(bad u p.K I B a).card := by
  let X := B.image fun x => u (a x) - x
  let Y := (opposite B (u ∘ a)).image fun e => u (a e.2) - e.1
  let Z := outputs u I (bad u p.K I B a)
  have sub : both (I.image u) B ⊆ X ∪ Y ∪ Z := by
    intro v hv
    obtain ⟨hd,hd'⟩ := mem_inter.mp hv
    obtain ⟨⟨s,x⟩,h₁,e₁⟩ := mem_image.mp hd
    obtain ⟨⟨y,t⟩,h₂,e₂⟩ := mem_image.mp hd'
    obtain ⟨hs,hx⟩ := mem_product.mp h₁
    obtain ⟨hy,ht⟩ := mem_product.mp h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    change u i - x = v at e₁
    change y - u j = v at e₂
    have he : u i + u j = x + y := by linarith
    by_cases h : (x,y) ∈ bad u p.K I B a
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(x,y),h,mem_image.mpr
        ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,he⟩,e₁⟩⟩)
    apply mem_union_left
    rcases clean p hu a hi hj hx hy he h with ha|⟨ha,hb⟩
    · exact mem_union_left _ (mem_image.mpr ⟨x,hx,by simpa [ha] using e₁⟩)
    have ho : (x,y) ∈ opposite B (u ∘ a) := by
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
      simp only [shift,Function.comp_apply,ha,hb]
      linarith
    exact mem_union_right _ (mem_image.mpr ⟨(x,y),ho,by simpa [hb] using e₁⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    (outputs_le p hu I _)

end
end FibSums.Charge
