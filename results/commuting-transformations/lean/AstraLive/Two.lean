import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

def perms (X : Type) [Fintype X] [DecidableEq X] : Finset (X → X) :=
  univ.filter Function.Bijective

theorem mem_perms {f : X → X} : f ∈ perms X ↔ Function.Bijective f := by simp [perms]

theorem two_perms (hn : Fintype.card X = 2) : Comm (perms X) ∧ (perms X).card = 2 := by
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (show (univ : Finset X).card = 2 by rwa [card_univ])
  have casesX (x : X) : x = a ∨ x = b := by
    have h := mem_univ x
    rwa [he,mem_insert,mem_singleton] at h
  let p := (Equiv.swap a b : X → X)
  have hp : id ≠ p := by
    intro h
    apply hab
    exact (congrFun h a).trans (Equiv.swap_apply_left a b)
  have hf : perms X = {id,p} := by
    ext f
    rw [mem_perms,mem_insert,mem_singleton]
    constructor
    · intro h
      have hne := h.injective.ne hab
      have hdet (g : X → X) (ha : f a = g a) (hb : f b = g b) : f = g := by
        funext x
        rcases casesX x with rfl | rfl
        · exact ha
        · exact hb
      rcases casesX (f a) with e | e
      · left
        exact hdet id e ((casesX (f b)).resolve_left fun t => hne (e.trans t.symm))
      · right
        have ht := (casesX (f b)).resolve_right fun t => hne (e.trans t.symm)
        exact hdet p (e.trans (Equiv.swap_apply_left a b).symm)
          (ht.trans (Equiv.swap_apply_right a b).symm)
    · rintro (rfl|rfl)
      · exact Function.bijective_id
      · exact (Equiv.swap a b).bijective
  rw [hf]
  refine ⟨?_,card_eq_two.mpr ⟨_,_,hp,rfl⟩⟩
  intro f h g k
  simp only [mem_insert,mem_singleton] at h k
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> rfl

end CommutingTransformations
