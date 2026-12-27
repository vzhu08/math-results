import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

namespace SplitAux

/-- Splitting an idempotent into a retraction and the inclusion of its image. -/
private structure Ret (B : Finset X) where
  r : X → ↥B
  fix : ∀ y : ↥B, r y = y

private abbrev Coll (B : Finset X) := Option ↥(Bᶜ)

private def pack (B : Finset X) (x : X) : Coll B :=
  if hx : x ∈ Bᶜ then some ⟨x, hx⟩ else none

private def onColl (B : Finset X) (f : X → X) : Coll B → Coll B
  | none => none
  | some x => pack B (f x)

variable {B : Finset X}

private def res (P : Ret B) (f : X → X) (x : ↥B) := P.r (f x)

private def Good (P : Ret B) (f : X → X) : Prop :=
  ∀ x, (P.r (f x) : X) = f (P.r x)

private lemma pack_none (x : X) : pack B x = none ↔ x ∈ B := by
  by_cases hx : x ∈ B <;> simp [pack, hx]

private lemma eq_outside {x y : X} (hx : x ∉ B) (he : pack B y = pack B x) : y = x := by
  unfold pack at he
  rw [dite_eq_left (mem_compl.mpr hx)] at he
  split at he
  · exact congrArg Subtype.val (Option.some.inj he)
  · contradiction

variable (P : Ret B)

omit [Fintype X] [DecidableEq X] in
private lemma fixed {x : X} (hx : x ∈ B) : (P.r x : X) = x :=
  congrArg Subtype.val (P.fix ⟨x, hx⟩)

omit [Fintype X] [DecidableEq X] in
private lemma res_val {f : X → X} (hf : Good P f) (x : ↥B) :
    (res P f x : X) = f x := by
  unfold res
  rw [hf, P.fix]

private lemma coll_pack {f : X → X} (hf : Good P f) (x : X) :
    onColl B f (pack B x) = pack B (f x) := by
  by_cases hx : x ∈ B
  · have hfx : f x ∈ B := by
      rw [← res_val P hf ⟨x, hx⟩]
      exact (res P f ⟨x, hx⟩).property
    rw [(pack_none x).mpr hx, (pack_none (f x)).mpr hfx]
    rfl
  · unfold pack
    rw [dite_eq_left (mem_compl.mpr hx)]
    rfl

/-- If the quotient loses a value, applying the restriction to the projected
input recovers it. -/
private lemma both_determine {f g : X → X} (hf : Good P f) (hg : Good P g)
    (hr : res P f = res P g) (hq : onColl B f = onColl B g) : f = g := by
  funext x
  have hp : pack B (f x) = pack B (g x) := by
    rw [← coll_pack P hf, ← coll_pack P hg, hq]
  by_cases hx : g x ∈ B
  · have hy : f x ∈ B := (pack_none _).mp (hp.trans ((pack_none _).mpr hx))
    calc
      f x = (P.r (f x) : X) := (fixed P hy).symm
      _ = (res P f (P.r x) : X) := by rw [hf, res_val P hf]
      _ = (res P g (P.r x) : X) := by rw [hr]
      _ = (P.r (g x) : X) := by rw [hg, res_val P hg]
      _ = g x := fixed P hx
  · exact eq_outside hx hp

variable {M : Finset (X → X)}

private lemma image_comm (hM : Comm M) (hm : ∀ f ∈ M, Good P f) :
    Comm (M.image (res P)) ∧ Comm (M.image (onColl B)) := by
  constructor
  · intro a ha b hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hb
    funext x
    apply Subtype.ext
    simp only [Function.comp_apply, res_val P (hm f hf), res_val P (hm g hg)]
    exact congrFun (hM f hf g hg) x
  · intro a ha b hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hb
    funext x
    cases x with
    | none => rfl
    | some x =>
      change onColl B f (pack B (g x)) = onColl B g (pack B (f x))
      rw [coll_pack P (hm f hf), coll_pack P (hm g hg)]
      exact congrArg (pack B) (congrFun (hM f hf g hg) x)

/-- Equality in the projection count gives every pair, without a closure assumption. -/
private lemma joint (hm : ∀ f ∈ M, Good P f) :
    M.card ≤ (M.image (res P)).card * (M.image (onColl B)).card ∧
    (M.card = (M.image (res P)).card * (M.image (onColl B)).card →
      ∀ a ∈ M.image (res P), ∀ b ∈ M.image (onColl B),
        ∃ f ∈ M, res P f = a ∧ onColl B f = b) := by
  let pair := fun f => (res P f, onColl B f)
  have hc : (M.image pair).card = M.card := by
    apply card_image_of_injOn
    intro f hf g hg h
    exact both_determine P (hm f hf) (hm g hg) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hs : M.image pair ⊆ M.image (res P) ×ˢ M.image (onColl B) := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hf, mem_image_of_mem _ hf⟩
  constructor
  · have h := card_le_card hs
    rwa [hc, card_product] at h
  · intro h a ha b hb
    have heq := eq_of_subset_of_card_le hs (by rw [hc, card_product, h])
    have hp : (a, b) ∈ M.image pair := heq.symm ▸ mem_product.mpr ⟨ha, hb⟩
    obtain ⟨f, hf, hf'⟩ := mem_image.mp hp
    exact ⟨f, hf, congrArg Prod.fst hf', congrArg Prod.snd hf'⟩

private lemma fixed_star {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : Finset (Y → Y)) (u : Y) (hu : ∀ f ∈ A, f u = u)
    (hl : 2 ≤ Fintype.card Y) (hs : Fintype.card Y ≤ 6) (ha : Shape A) : Star A u := by
  unfold Shape at ha
  rw [ite_eq_left hs] at ha
  rcases ha with ⟨z, hz⟩ | ⟨_, hp⟩
  · have hzu : z = u := hu (fun _ => z) ((hz _).mpr fun _ => Or.inr rfl)
    rwa [← hzu]
  · let _ : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp hl
    obtain ⟨v, hv⟩ := exists_ne u
    have he := hu (Equiv.swap u v) ((hp _).mpr (Equiv.swap u v).bijective)
    rw [Equiv.swap_apply_left] at he
    exact (hv he).elim

private lemma assemble (hm : ∀ f ∈ M, Good P f)
    (hpair : ∀ a ∈ M.image (res P), ∀ b ∈ M.image (onColl B),
      ∃ f ∈ M, res P f = a ∧ onColl B f = b)
    (z : ↥B) (hout : ∀ x ∉ B, P.r x = z)
    (hr : Star (M.image (res P)) z) (hq : Star (M.image (onColl B)) none) :
    Star M (z : X) := by
  intro f
  constructor
  · intro hf x
    have hres := (hr _).mp (mem_image_of_mem (res P) hf)
    have inB (y : ↥B) : f y = y ∨ f y = (z : X) := by
      rw [← res_val P (hm f hf) y]
      exact (hres y).imp (congrArg Subtype.val) (congrArg Subtype.val)
    by_cases hx : x ∈ B
    · exact inB ⟨x, hx⟩
    have hc := (hq _).mp (mem_image_of_mem (onColl B) hf) (pack B x)
    rw [coll_pack P (hm f hf)] at hc
    rcases hc with he | he
    · exact Or.inl (eq_outside hx he)
    · right
      have hfx := (pack_none _).mp he
      calc
        f x = (P.r (f x) : X) := (fixed P hfx).symm
        _ = f (P.r x) := hm f hf x
        _ = z := by rw [hout x hx]; exact (inB z).elim id id
  · intro hf
    have hg : Good P f := by
      intro x
      by_cases hx : x ∈ B
      · rw [fixed P hx]
        rcases hf x with h | h
        · rw [h, fixed P hx]
        · rw [h, P.fix]
      · have hfz : f z = z := (hf z).elim id id
        rw [hout x hx, hfz]
        rcases hf x with h | h
        · rw [h, hout x hx]
        · rw [h, P.fix]
    have hs : res P f ∈ M.image (res P) := by
      apply (hr _).mpr
      intro y
      rcases hf y with hy | hy
      · left; apply Subtype.ext; rw [res_val P hg, hy]
      · right; apply Subtype.ext; rw [res_val P hg, hy]
    have ht : onColl B f ∈ M.image (onColl B) := by
      apply (hq _).mpr
      intro y
      cases y with
      | none => exact Or.inl rfl
      | some y =>
        change pack B (f y) = some y ∨ pack B (f y) = none
        rcases hf y with hy | hy
        · left
          rw [hy, pack, dite_eq_left y.property]
        · right
          rw [hy]
          exact (pack_none _).mpr z.property
    obtain ⟨g, hg', gr, gq⟩ := hpair _ hs _ ht
    have hgf := both_determine P (hm g hg') hg gr gq
    rwa [← hgf]

/-- The quotient fixes the collapsed point. Pairing a restriction with quotient
identity shows that every projected outside point is fixed by every restriction. -/
private lemma split_shape (hm : ∀ f ∈ M, Good P f)
    (hpair : ∀ a ∈ M.image (res P), ∀ b ∈ M.image (onColl B),
      ∃ f ∈ M, res P f = a ∧ onColl B f = b)
    (hu : B.card < Fintype.card X) (hk : 2 ≤ Fintype.card ↥B)
    (hl : 2 ≤ Fintype.card (Coll B)) (hk' : Fintype.card ↥B ≤ 6)
    (hl' : Fintype.card (Coll B) ≤ 6) (hs : Fintype.card X ≤ 6)
    (hr : Shape (M.image (res P))) (hq : Shape (M.image (onColl B))) : Shape M := by
  have hqstar : Star (M.image (onColl B)) none := by
    refine fixed_star _ none ?_ hl hl' hq
    intro b hb
    obtain ⟨g, _, rfl⟩ := mem_image.mp hb
    rfl
  have hid : id ∈ M.image (onColl B) := (hqstar _).mpr fun _ => Or.inl rfl
  have hfix (x : X) (hx : x ∉ B) (a : ↥B → ↥B) (ha : a ∈ M.image (res P)) :
      a (P.r x) = P.r x := by
    obtain ⟨f, hf, rfl, hfq⟩ := hpair a ha id hid
    have hfx : f x = x := eq_outside hx (by rw [← coll_pack P (hm f hf), hfq]; rfl)
    apply Subtype.ext
    rw [res_val P (hm f hf), ← hm f hf x, hfx]
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset X).card by rwa [card_univ])
  let z := P.r x
  have hrstar : Star (M.image (res P)) z := fixed_star _ _ (hfix x hx) hk hk' hr
  have hconst : (fun _ => z) ∈ M.image (res P) := (hrstar _).mpr fun _ => Or.inr rfl
  have hout : ∀ y ∉ B, P.r y = z := fun y hy => (hfix y hy _ hconst).symm
  rw [Shape, ite_eq_left hs]
  exact Or.inl ⟨z, assemble P hm hpair z hout hrstar hqstar⟩

private lemma equality_factors {m a b k l n : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hn : k + l - 1 = n) (prod : ProductBound) (hp : m ≤ a * b)
    (ha : a ≤ bound k) (hb : b ≤ bound l) (ha0 : 0 < a) (hb0 : 0 < b) :
    m ≤ bound n ∧ (m = bound n → n ≤ 6 ∧ m = a * b ∧ a = bound k ∧ b = bound l) := by
  obtain ⟨hupper, hstrict⟩ := prod k l hk hl
  rw [hn] at hupper hstrict
  have hp' := Nat.mul_le_mul ha hb
  constructor
  · exact hp.trans (hp'.trans hupper)
  · intro he
    have hs : n ≤ 6 := by
      by_contra h
      have := hstrict (by omega)
      omega
    refine ⟨hs, by omega, ?_, ?_⟩
    · by_contra h
      have hlt := (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne ha h) hb0).trans_le
        (Nat.mul_le_mul_left (bound k) hb)
      omega
    · by_contra h
      have hlt := (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hb h) ha0).trans_le
        (Nat.mul_le_mul_right (bound l) ha)
      omega

end SplitAux

open SplitAux

theorem split_case {X : Type} [Fintype X] [DecidableEq X]
    (M : Finset (X → X)) (hM : Comm M) (e : X → X) (he : e ∈ M)
    (hee : ∀ x, e (e x) = e x) (hk : 2 ≤ (Finset.univ.image e).card)
    (hu : (Finset.univ.image e).card < Fintype.card X)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
      Nonempty Y → Fintype.card Y < Fintype.card X → Claim Y)
    (prod : ProductBound) : Conclusion M := by
  let B := univ.image e
  have hef : ∀ x ∈ B, e x = x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact hee y
  let P : Ret B :=
    { r := fun x => ⟨e x, mem_image_of_mem e (mem_univ x)⟩
      fix := fun y => Subtype.ext (hef y y.property) }
  have hm : ∀ f ∈ M, Good P f := fun f hf x => congrFun (hM e he f hf) x
  change 2 ≤ B.card at hk
  change B.card < Fintype.card X at hu
  have hbc : Fintype.card ↥B = B.card := Fintype.card_coe B
  have hcc : Fintype.card (Coll B) = Fintype.card X - B.card + 1 := by
    unfold Coll
    rw [Fintype.card_option, Fintype.card_coe, card_compl]
  have hk' : 2 ≤ Fintype.card ↥B := by omega
  have hl' : 2 ≤ Fintype.card (Coll B) := by omega
  obtain ⟨hs, ht⟩ := image_comm P hM hm
  have hi := ih ↥B (Fintype.card_pos_iff.mp (by omega)) (by omega) _ hs
  have hj := ih (Coll B) (Fintype.card_pos_iff.mp (by omega)) (by omega) _ ht
  obtain ⟨hp, hall⟩ := joint P hm
  have hneI : 0 < (M.image (res P)).card :=
    card_pos.mpr ⟨_, mem_image_of_mem _ he⟩
  have hneJ : 0 < (M.image (onColl B)).card :=
    card_pos.mpr ⟨_, mem_image_of_mem _ he⟩
  have hn : Fintype.card ↥B + Fintype.card (Coll B) - 1 = Fintype.card X := by omega
  obtain ⟨hupper, heq⟩ := equality_factors hk' hl' hn prod hp hi.1 hj.1 hneI hneJ
  refine ⟨hupper, fun heq' => ?_⟩
  obtain ⟨hsmall, hpair, hI, hJ⟩ := heq heq'
  exact split_shape P hm (hall hpair) hu hk' hl' (by omega) (by omega) hsmall
    (hi.2 hI) (hj.2 hJ)

end CommutingTransformations
