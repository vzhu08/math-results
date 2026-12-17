import AstraLive.Model

noncomputable section
open Propelinear
namespace BinaryCube
variable {I J P : Type}

theorem orbit (g : Motion I) : g • origin I = g.v :=
  funext fun i => Bool.xor_false (g.v i)

theorem vector_count [Fintype I] : Nat.card (Vec I) = 2 ^ Fintype.card I := by
  unfold Vec
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool]

def changeIndex (e : I ≃ J) (g : Motion I) : Motion J :=
  ⟨g.v ∘ e.symm,e.permCongr g.p⟩

theorem index_vec (e : I ≃ J) (g : Motion I) (i : I) :
    (changeIndex e g).v (e i) = g.v i := by
  change g.v (e.symm (e i)) = _
  rw [e.symm_apply_apply]

theorem index_perm (e : I ≃ J) (g : Motion I) (i : I) :
    (changeIndex e g).p (e i) = e (g.p i) := by
  change e (g.p (e.symm (e i))) = _
  rw [e.symm_apply_apply]

theorem index_mul (e : I ≃ J) (g h : Motion I) :
    changeIndex e (g*h) = changeIndex e g * changeIndex e h := by
  apply Motion.ext
  · funext j
    change (g.v (e.symm j) ^^ h.v (g.p (e.symm j))) =
      (g.v (e.symm j) ^^ h.v (e.symm (e (g.p (e.symm j)))))
    rw [e.symm_apply_apply]
  apply Equiv.Perm.ext
  intro j
  change e (h.p (g.p (e.symm j))) = e (h.p (e.symm (e (g.p (e.symm j)))))
  rw [e.symm_apply_apply]

theorem closed_group {G : Type} [Group G] [Finite G] (S : Set G) (h : S.Nonempty)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : ∃ C : Subgroup G, (C : Set G) = S := by
  have onto (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) : ∃ z ∈ S, x*z = y := by
    let f : S → S := fun z => ⟨x*z.1,hm x hx _ z.2⟩
    have hi : Function.Injective f := fun a b h =>
      Subtype.ext (mul_left_cancel (show x*a.1 = x*b.1 from congrArg Subtype.val h))
    obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.mp hi) ⟨y,hy⟩
    exact ⟨z.1,z.2,congrArg Subtype.val hz⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,he⟩ := onto x hx x hx
  have ho : (1 : G) ∈ S := (mul_left_cancel (he.trans (mul_one x).symm) : y = 1) ▸ hy
  have hinv (a : G) (ha : a ∈ S) : a⁻¹ ∈ S := by
    obtain ⟨z,hz,h⟩ := onto a ha 1 ho
    exact (mul_left_cancel (h.trans (mul_inv_cancel a).symm) : z = a⁻¹) ▸ hz
  let C : Subgroup G := {
    carrier := S
    one_mem' := ho
    mul_mem' := fun ha hb => hm _ ha _ hb
    inv_mem' := fun ha => hinv _ ha }
  exact ⟨C,rfl⟩

theorem realize [Finite J] [Nonempty P] (e : I ≃ J) (word : P → Motion I)
    (hinj : Function.Injective (fun x => (word x).v))
    (hm : ∀ x y, ∃ z, word z = word x * word y) :
    ∃ C : Subgroup (Motion J), freeAt (origin J) C ∧ Nat.card C = Nat.card P ∧
      ∀ g, g ∈ C ↔ ∃ x, changeIndex e (word x) = g := by
  let f (x : P) := changeIndex e (word x)
  have hi {x y} (h : (f x).v = (f y).v) : x = y := by
    apply hinj
    funext i
    exact (index_vec e (word x) i).symm.trans
      ((congrFun h (e i)).trans (index_vec e (word y) i))
  have hc : ∀ g ∈ Set.range f, ∀ h ∈ Set.range f, g*h ∈ Set.range f := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := hm x y
    exact ⟨z,by unfold f; rw [hz,index_mul]⟩
  obtain ⟨C,he⟩ := closed_group _ (Set.range_nonempty f) hc
  have mem (g : Motion J) : g ∈ C ↔ ∃ x, f x = g := by
    change g ∈ (C : Set (Motion J)) ↔ _
    rw [he]
    rfl
  refine ⟨C,?_,?_,mem⟩
  · intro g hg h hh eq
    obtain ⟨x,rfl⟩ := (mem g).mp hg
    obtain ⟨y,rfl⟩ := (mem h).mp hh
    rw [orbit,orbit] at eq
    exact congrArg f (hi eq)
  change Nat.card ↥(C : Set (Motion J)) = _
  rw [he]
  exact Nat.card_range_of_injective (f := f) (fun _ _ h => hi (congrArg Motion.v h))

end BinaryCube
