import AstraLive.Shapes
import AstraLive.Power

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

def Largest (M : Finset (X → X)) : Prop :=
  ∀ A : Finset (X → X), Comm A → A.card ≤ M.card

theorem closure (M : Finset (X → X)) (hc : Comm M) (hl : Largest M) :
    id ∈ M ∧ Closed M := by
  have add (h : X → X) (hh : ∀ g ∈ M, h ∘ g = g ∘ h) : h ∈ M := by
    have comm : Comm (insert h M) := by
      intro f hf g hg
      rcases mem_insert.mp hf with rfl | hfm <;> rcases mem_insert.mp hg with rfl | hgm
      · rfl
      · exact hh _ hgm
      · exact (hh _ hfm).symm
      · exact hc _ hfm _ hgm
    have he := eq_of_subset_of_card_le (subset_insert h M) (hl _ comm)
    exact he.symm ▸ mem_insert_self h M
  refine ⟨add id (fun _ _ => rfl), ?_⟩
  intro f hf g hg
  apply add
  intro p hp
  rw [Function.comp_assoc,hc g hg p hp,← Function.comp_assoc,hc f hf p hp,Function.comp_assoc]

theorem largest_to_all (hne : Nonempty X)
    (h : ∀ M : Finset (X → X), Comm M → Largest M → Conclusion M) :
    Claim X := by
  let S := univ.filter (Comm (X := X))
  have hmem (M : Finset (X → X)) : M ∈ S ↔ Comm M := by simp [S]
  obtain ⟨M,hM,_⟩ := attain hne
  obtain ⟨A,hA,hea⟩ := S.exists_mem_eq_sup ⟨M,(hmem M).mpr hM⟩ Finset.card
  have hl : Largest A := by
    intro T ht
    rw [← hea]
    exact le_sup (f := Finset.card) ((hmem T).mpr ht)
  have hu := (h A ((hmem A).mp hA) hl).1
  intro T ht
  refine ⟨(hl T ht).trans hu, fun he => ?_⟩
  exact (h T ht (fun B hb => (hl B hb).trans (hu.trans he.ge))).2 he

theorem small_case (M : Finset (X → X)) (hM : Comm M) (hc : Closed M) (hi : id ∈ M)
    (hne : Nonempty X) (hn : Fintype.card X ≤ 2) : Conclusion M := by
  have hs : Fintype.card X ≤ 6 := by omega
  have star (z : X) (hz : ∀ f ∈ M, f z = z) : Conclusion M := by
    have sub : M ⊆ stars z := by
      intro f hf
      apply (mem_stars z f).mpr
      intro x
      by_cases h : x = z
      · exact .inr ((congrArg f h).trans (hz f hf))
      by_contra! ho
      have ht : ({f x,x,z} : Finset X).card = 3 := by
        rw [card_insert_of_notMem (by simp [ho.1, ho.2]),card_insert_of_notMem (by simp [h]),
          card_singleton]
      have := card_le_univ ({f x,x,z} : Finset X)
      omega
    have he : (stars z).card = bound (Fintype.card X) := by
      rw [bound,ite_eq_left hs]; exact (star_example z).2
    refine ⟨(card_le_card sub).trans he.le,fun e => ?_⟩
    rw [Shape,ite_eq_left hs, eq_of_subset_of_card_le sub (he.trans e.symm).le]
    exact .inl ⟨z,mem_stars z⟩
  by_cases ht : Fintype.card X = 2
  case neg =>
    obtain ⟨z⟩ := hne
    exact star z (fun f _ => card_le_one.mp
      (show (univ : Finset X).card ≤ 1 by rw [card_univ]; omega)
      _ (mem_univ _) _ (mem_univ _))
  by_cases hN : ∃ f ∈ M, ¬Function.Bijective f
  · have hno : ¬ProperRetraction M := by
      rintro ⟨e,_,_,_,_⟩
      omega
    obtain ⟨z,hz,_⟩ := common_sink M hM hc hi hno hN hne
    exact star z hz
  have sub : M ⊆ perms X := by
    intro f hf
    apply mem_perms.mpr
    by_contra h
    exact hN ⟨f,hf,h⟩
  have he : (perms X).card = bound (Fintype.card X) := by
    rw [(two_perms ht).2,ht]; rfl
  refine ⟨(card_le_card sub).trans he.le,fun e => ?_⟩
  rw [Shape,ite_eq_left hs,eq_of_subset_of_card_le sub (he.trans e.symm).le]
  exact .inr ⟨ht,fun _ => mem_perms⟩

end CommutingTransformations
