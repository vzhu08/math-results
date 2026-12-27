import AstraLive.Numbers
import AstraLive.Two

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

def stars (z : X) : Finset (X → X) :=
  univ.filter fun f => ∀ x, f x = x ∨ f x = z

theorem mem_stars (z : X) : Star (stars z) z := by
  intro f
  simp only [stars,mem_filter,mem_univ,true_and]

theorem star_example (z : X) : Comm (stars z) ∧ (stars z).card = 2^(Fintype.card X-1) := by
  constructor
  · intro f hf g hg
    have h := (mem_stars z f).mp hf
    have k := (mem_stars z g).mp hg
    have hfz : f z = z := (h z).elim id id
    have hgz : g z = z := (k z).elim id id
    funext x
    simp only [Function.comp_apply]
    rcases h x with he | he <;> rcases k x with hk | hk <;> rw [he, hk] <;>
      simp only [he, hfz, hgz]
  let D := univ.erase z
  let make (v : ↥D → Bool) (x : X) : X :=
    if h : x ∈ D then if v ⟨x,h⟩ then x else z else z
  have inj : Function.Injective make := by
    intro v w he
    funext x
    have hx := (mem_erase.mp x.property).1
    have ht := congrFun he x.val
    simp only [make,dite_eq_left x.property] at ht
    cases hv : v x <;> cases hw : w x <;> first | rfl | simp [hv,hw,hx,hx.symm] at ht
  have hs : stars z = univ.image make := by
    ext f
    rw [mem_stars,mem_image]
    constructor
    · intro h
      refine ⟨fun a => decide (f a = a.val),mem_univ _,?_⟩
      funext x
      by_cases hx : x ∈ D
      · simp only [make,dite_eq_left hx,decide_eq_true_eq]
        split
        · exact ‹f x = x›.symm
        · exact ((h x).resolve_left ‹f x ≠ x›).symm
      · have he : x = z := by simpa [D] using hx
        rw [show make (fun a => decide (f a = a.val)) x = z from dite_eq_right hx,he]
        exact ((h z).elim id id).symm
    · rintro ⟨v,_,rfl⟩ x
      unfold make
      split
      · split <;> simp
      · exact .inr rfl
  rw [hs,card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]

def nulls (R : Finset X) (z : X) : Finset (X → X) :=
  insert id (univ.filter fun f => (∀ x, f x ∈ R) ∧ ∀ x ∈ R, f x = z)

theorem mem_nulls (R : Finset X) (z : X) : NullFamily (nulls R z) R z := by
  intro f
  simp only [nulls,mem_insert,mem_filter,mem_univ,true_and]

theorem null_example (R : Finset X) (z : X) (hz : z ∈ R) (hr : R.card < Fintype.card X) :
    Comm (nulls R z) ∧ (nulls R z).card = 1 + R.card^(Fintype.card X - R.card) := by
  constructor
  · intro f hf g hg
    rcases (mem_nulls R z f).mp hf with rfl | ⟨hf,h⟩
    · rfl
    rcases (mem_nulls R z g).mp hg with rfl | ⟨hg,k⟩
    · rfl
    exact funext fun x => (h _ (hg x)).trans (k _ (hf x)).symm
  let make (v : ↥(Rᶜ) → ↥R) (x : X) : X :=
    if h : x ∈ Rᶜ then v ⟨x,h⟩ else z
  have inj : Function.Injective make := by
    intro v w he
    funext x
    apply Subtype.ext
    simpa only [make,dite_eq_left x.property] using congrFun he x.val
  have hs : (univ.filter fun f : X → X => (∀ x, f x ∈ R) ∧ ∀ x ∈ R, f x = z) =
      univ.image make := by
    ext f
    simp only [mem_filter,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨h,k⟩
      refine ⟨fun x => ⟨f x,h x⟩,?_⟩
      funext x
      unfold make
      split
      · rfl
      · exact (k x (by simpa using ‹x ∉ Rᶜ›)).symm
    · rintro ⟨v,rfl⟩
      constructor
      · intro x
        unfold make
        split
        · exact (v _).property
        · exact hz
      · intro x hx
        exact dite_eq_right (fun h => mem_compl.mp h hx)
  have hnot : (id : X → X) ∉ univ.image make := by
    rw [← hs]
    intro h
    have hv : univ ⊆ R := fun x _ => (mem_filter.mp h).2.1 x
    have hcap := card_le_card hv
    rw [card_univ] at hcap
    omega
  rw [nulls, hs, card_insert_of_notMem hnot, card_image_of_injective _ inj, card_univ,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,card_compl,add_comm]

end CommutingTransformations
