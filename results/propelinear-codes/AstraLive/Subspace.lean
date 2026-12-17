import AstraLive.Matching

noncomputable section
open Propelinear
namespace BinaryCube
variable {n k d : ℕ} {F : Set (Set (Vec (Fin n)))}

private def tr (x : Vec (Fin n)) : Motion (Fin n) := ⟨x,1⟩

private theorem subgroup (hF : LinearCode n k d F) (U : F) :
    ∃ C : Subgroup (Motion (Fin n)), (C : Set (Motion (Fin n))) = tr '' U.1 := by
  have hu := hF.1 U.1 U.2
  apply closed_group
  · exact ⟨_,_,hu.1,rfl⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,hu.2.1 x hx y hy,rfl⟩

theorem translate (hF : LinearCode n k d F) :
    ∃ G : Set (Subgroup (Motion (Fin n))),
      Packing (origin (Fin n)) (2^k) (2^(k-(d+1)/2)) G ∧
      (∀ C ∈ G, Pure C) ∧ G.ncard = F.ncard := by
  classical
  let f (U : F) := (subgroup hF U).choose
  have sub (U : F) : (f U : Set (Motion (Fin n))) = tr '' U.1 :=
    (subgroup hF U).choose_spec
  have mem (U : F) (g : Motion (Fin n)) : g ∈ f U ↔ g.v ∈ U.1 ∧ g.p = 1 := by
    change g ∈ (f U : Set (Motion (Fin n))) ↔ _
    rw [sub]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,rfl⟩
    rintro ⟨hv,hp⟩
    exact ⟨g.v,hv,Motion.ext rfl hp.symm⟩
  have hi : Function.Injective f := by
    intro U V he
    apply Subtype.ext
    ext x
    have e := mem U (tr x)
    rw [he,mem] at e
    simpa only [tr,and_true] using e.symm
  refine ⟨Set.range f,⟨?_,?_⟩,?_,(Set.ncard_range_of_injective hi).trans (Nat.card_coe_set_eq F)⟩
  · rintro _ ⟨U,rfl⟩
    constructor
    · intro a ha b hb he
      rw [orbit,orbit] at he
      exact Motion.ext he (((mem U _).mp ha).2.trans ((mem U _).mp hb).2.symm)
    change Nat.card ↥(f U : Set (Motion (Fin n))) = _
    rw [Nat.card_coe_set_eq, sub, Set.ncard_image_of_injective _ (show Function.Injective
        (tr (n := n)) from fun _ _ e => congrArg Motion.v e)]
    exact (hF.1 U U.2).2.2
  · rintro _ ⟨U,rfl⟩ _ ⟨V,rfl⟩ hne
    have hn : U.1 ≠ V.1 := fun e => hne (congrArg f (Subtype.ext e))
    apply le_trans _ (hF.2 U U.2 V V.2 hn)
    let g : ↥(f U ⊓ f V) → ↥(U.1 ∩ V.1) := fun a =>
      ⟨a.1.v, ((mem U _).mp a.2.1).1, ((mem V _).mp a.2.2).1⟩
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_le_card_of_injective g
    intro a b hab
    exact Subtype.ext (Motion.ext (congrArg Subtype.val hab)
      (((mem U _).mp a.2.1).2.trans ((mem U _).mp b.2.1).2.symm))
  rintro _ ⟨U,rfl⟩ g hg
  exact ((mem U _).mp hg).2

private theorem flip (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  revert h a b c d
  decide

private theorem cancel (a b c : Bool) (h : (a ^^ c) = (b ^^ c)) : a = b := by
  revert h a b c
  decide

theorem product_bound (hF : LinearCode n k d F)
    (U : Set (Vec (Fin n))) (hu : U ∈ F) (V : Set (Vec (Fin n))) (hv : V ∈ F) :
    U.ncard * V.ncard ≤ 2^n * (U ∩ V).ncard := by
  classical
  let Z := ↥U × ↥V
  let _ : Nonempty Z := ⟨(⟨_,(hF.1 U hu).1⟩,⟨_,(hF.1 V hv).1⟩)⟩
  let s : Z → Vec (Fin n) := fun z i => z.1.1 i ^^ z.2.1 i
  let rep (z : Z) := Function.invFun s (s z)
  have hs (z : Z) : s z = s (rep z) := (Function.invFun_eq (f := s) (b := s z) ⟨z,rfl⟩).symm
  let t (z : Z) : Vec (Fin n) := fun i => z.1.1 i ^^ (rep z).1.1 i
  have ht (z : Z) : t z = fun i => z.2.1 i ^^ (rep z).2.1 i :=
    funext fun i => flip _ _ _ _ (congrFun (hs z) i)
  have both (z : Z) : t z ∈ U ∩ V := by
    refine ⟨(hF.1 U hu).2.1 _ z.1.2 _ (rep z).1.2,?_⟩
    rw [ht]
    exact (hF.1 V hv).2.1 _ z.2.2 _ (rep z).2.2
  let g : Z → Vec (Fin n) × ↥(U ∩ V) := fun z => (s z,⟨t z,both z⟩)
  have hi : Function.Injective g := by
    intro a b h
    have e : rep a = rep b := congrArg (Function.invFun s) (congrArg Prod.fst h)
    have eq : t a = t b := congrArg (fun z => z.2.1) h
    apply Prod.ext
    · apply Subtype.ext
      unfold t at eq
      rw [e] at eq
      exact funext fun i => cancel _ _ _ (congrFun eq i)
    apply Subtype.ext
    rw [ht,ht,e] at eq
    exact funext fun i => cancel _ _ _ (congrFun eq i)
  have h := Nat.card_le_card_of_injective g hi
  unfold Z at h
  rw [Nat.card_prod, Nat.card_prod,vector_count,Fintype.card_fin, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq] at h
  exact h

end BinaryCube
