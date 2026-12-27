import AstraLive.Families

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

theorem attain (hne : Nonempty X) :
    ∃ M : Finset (X → X), Comm M ∧ M.card = bound (Fintype.card X) := by
  by_cases h : Fintype.card X ≤ 6
  · obtain ⟨z⟩ := hne
    rw [bound,ite_eq_left h]
    exact ⟨_,star_example z⟩
  obtain ⟨r,hr,hrn,hopt⟩ := optimizing (Fintype.card X) (by omega)
  obtain ⟨R,_,hR⟩ := exists_subset_card_eq (show r ≤ (univ : Finset X).card by
    rw [card_univ]; omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  rw [bound,ite_eq_right h,← hopt,← hR]
  exact ⟨_,null_example R z hz (by omega)⟩

theorem shape_suffices (M : Finset (X → X)) (h : Shape M) :
    Comm M ∧ M.card = bound (Fintype.card X) := by
  unfold Shape at h
  unfold bound
  split at h
  next hn =>
    rw [ite_eq_left hn]
    rcases h with ⟨z,hz⟩ | ⟨ht,hp⟩
    · have he : M = stars z := Finset.ext fun f => (hz f).trans (mem_stars z f).symm
      rw [he]
      exact star_example _
    · have he : M = perms X := Finset.ext fun f => (hp f).trans mem_perms.symm
      rw [he,ht]
      exact two_perms ht
  next hn =>
    obtain ⟨R,z,hz,he,hf⟩ := h
    have hr := card_le_univ R
    have hg := (arithmetic (Fintype.card X) (by omega)).gap R.card hr he (by omega)
    have hM : M = nulls R z := Finset.ext fun f => (hf f).trans (mem_nulls R z f).symm
    rw [hM,ite_eq_right hn,← he]
    exact null_example R z hz (by omega)

end CommutingTransformations
