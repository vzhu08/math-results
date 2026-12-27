import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations
namespace IdealCase

variable {X : Type} [Fintype X] [DecidableEq X]

def singular (M : Finset (X → X)) := M.filter (fun f => ¬Function.Bijective f)

def targets (M : Finset (X → X)) : Finset X :=
  univ.filter fun x => ∃ f ∈ singular M, ∃ a, f a = x

def predecessors (M : Finset (X → X)) (x : X) : Finset X :=
  univ.filter fun y => ∃ f ∈ M, f y = x

variable {M : Finset (X → X)} {x y z : X} {f g : X → X}

theorem mem_singular : f ∈ singular M ↔ f ∈ M ∧ ¬Function.Bijective f :=
  mem_filter

theorem mem_targets : x ∈ targets M ↔ ∃ f ∈ singular M, ∃ a, f a = x := by
  simp only [targets, mem_filter, mem_univ, true_and]

theorem mem_pred : y ∈ predecessors M x ↔ ∃ f ∈ M, f y = x := by
  simp only [predecessors, mem_filter, mem_univ, true_and]

theorem singular_value (hf : f ∈ singular M) (x : X) : f x ∈ targets M :=
  mem_targets.mpr ⟨f,hf,x,rfl⟩

theorem comp_singular (hclosed : Closed M) (hg : g ∈ M) (hf : f ∈ singular M) :
    g ∘ f ∈ singular M := by
  obtain ⟨hf,hn⟩ := mem_singular.mp hf
  exact mem_singular.mpr ⟨hclosed _ hg _ hf,
    fun h => hn (Finite.injective_iff_bijective.mp h.injective.of_comp)⟩

theorem split_card (M : Finset (X → X)) :
    (units M).card + (singular M).card = M.card :=
  card_filter_add_card_filter_not Function.Bijective

/-- Moving back along a singular arrow strictly decreases the set of
predecessors away from the common fixed point. -/
theorem pred_lt (hclosed : Closed M) (hid : id ∈ M)
    (hfix : ∀ f ∈ M, f z = z)
    (hsing : ∀ f ∈ M, ¬Function.Bijective f → ∀ x, f x = x → x = z)
    (hf : f ∈ singular M) (he : f y = x) (hx : x ≠ z) :
    (predecessors M y).card < (predecessors M x).card := by
  have hf' := (mem_singular.mp hf).1
  have hsub : predecessors M y ⊆ predecessors M x := by
    intro a ha
    obtain ⟨g,hg,hy⟩ := mem_pred.mp ha
    exact mem_pred.mpr ⟨f ∘ g,hclosed _ hf' _ hg, (congrArg f hy).trans he⟩
  apply card_lt_card
  refine (ssubset_iff_of_subset hsub).mpr ⟨x,mem_pred.mpr ⟨id,hid,rfl⟩,?_⟩
  intro hm
  obtain ⟨g,hg,hgx⟩ := mem_pred.mp hm
  obtain ⟨hgf,hgf'⟩ := mem_singular.mp (comp_singular hclosed hg hf)
  have hy : y = z := hsing _ hgf hgf' y ((congrArg g he).trans hgx)
  exact hx (he.symm.trans ((congrArg f hy).trans (hfix _ hf')))

/-- Every point other than z comes from the complement of the singular images. -/
theorem generated (hclosed : Closed M) (hid : id ∈ M)
    (hfix : ∀ f ∈ M, f z = z)
    (hsing : ∀ f ∈ M, ¬Function.Bijective f → ∀ x, f x = x → x = z)
    (x : X) (hx : x ≠ z) :
    ∃ a ∈ (targets M)ᶜ, ∃ f ∈ M, f a = x := by
  generalize hn : (predecessors M x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases ht : x ∈ targets M
    · obtain ⟨f,hf,y,he⟩ := mem_targets.mp ht
      have hf' := (mem_singular.mp hf).1
      have hy : y ≠ z := fun e => hx (he.symm.trans ((congrArg f e).trans (hfix _ hf')))
      have hlt := pred_lt hclosed hid hfix hsing hf he hx
      rw [hn] at hlt
      obtain ⟨a,ha,g,hg,hga⟩ := ih _ hlt y hy rfl
      exact ⟨a,ha,f ∘ g,hclosed _ hf' _ hg,(congrArg f hga).trans he⟩
    · exact ⟨x,mem_compl.mpr ht,id,hid,rfl⟩

def Determines (M : Finset (X → X)) (S : Finset X) : Prop :=
  ∀ f ∈ M, ∀ g ∈ M, (∀ a ∈ S, f a = g a) → f = g

theorem determined (hM : Comm M) (hclosed : Closed M) (hid : id ∈ M)
    (hfix : ∀ f ∈ M, f z = z)
    (hsing : ∀ f ∈ M, ¬Function.Bijective f → ∀ x, f x = x → x = z) :
    Determines M (targets M)ᶜ := by
  intro f hf g hg he
  funext x
  by_cases hx : x = z
  · rw [hx,hfix _ hf,hfix _ hg]
  obtain ⟨a,ha,k,hk,hka⟩ := generated hclosed hid hfix hsing x hx
  rw [← hka]
  exact (congrFun (hM _ hf _ hk) a).trans
    ((congrArg k (he a ha)).trans (congrFun (hM _ hg _ hk) a).symm)

theorem unit_preserves {u : X → X} (hclosed : Closed M)
    (hu : u ∈ units M) (hx : x ∈ (targets M)ᶜ) : u x ∈ (targets M)ᶜ := by
  obtain ⟨hu,hbij⟩ := mem_filter.mp hu
  have hsub : (targets M).image u ⊆ targets M := by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨f,hf,a,rfl⟩ := mem_targets.mp hb
    exact singular_value (comp_singular hclosed hu hf) a
  have he := eq_of_subset_of_card_le hsub (card_image_of_injective _ hbij.injective).ge
  apply mem_compl.mpr
  intro h
  rw [← he] at h
  obtain ⟨b,hb,hbx⟩ := mem_image.mp h
  exact mem_compl.mp hx ((hbij.injective hbx) ▸ hb)

/-- At a moved source one evaluation is redundant. -/
theorem erase_source (hM : Comm M) (hclosed : Closed M) (hid : id ∈ M)
    (hd : Determines M (targets M)ᶜ)
    {u : X → X} (hu : u ∈ units M) (hne : u ≠ id) :
    ∃ a ∈ (targets M)ᶜ, Determines M ((targets M)ᶜ.erase a) := by
  have hu' := (mem_filter.mp hu).1
  have hm : ∃ a ∈ (targets M)ᶜ, u a ≠ a := by
    by_contra h
    exact hne (hd _ hu' _ hid (fun a ha => by
      by_contra he
      exact h ⟨a,ha,he⟩))
  obtain ⟨a,ha,hua⟩ := hm
  have hb : u a ∈ (targets M)ᶜ.erase a :=
    mem_erase.mpr ⟨hua,unit_preserves hclosed hu ha⟩
  refine ⟨a,ha,?_⟩
  intro f hf g hg he
  apply hd _ hf _ hg
  intro x hx
  by_cases e : x = a
  · subst x
    apply (mem_filter.mp hu).2.injective
    exact (congrFun (hM _ hu' _ hf) a).trans
      ((he _ hb).trans (congrFun (hM _ hg _ hu') a))
  exact he x (mem_erase.mpr ⟨e,hx⟩)

variable {S : Finset X}

def evaluate (M : Finset (X → X)) (S : Finset X) (f : ↥(singular M)) :
    ↥S → ↥(targets M) := fun a => ⟨f.val a.val, singular_value f.property a.val⟩

theorem eval_inj (hd : Determines M S) : Function.Injective (evaluate M S) := by
  intro f g he
  apply Subtype.ext
  apply hd _ (mem_singular.mp f.property).1 _ (mem_singular.mp g.property).1
  intro x hx
  exact congrArg Subtype.val (congrFun he ⟨x,hx⟩)

theorem count_le (hd : Determines M S) : (singular M).card ≤ (targets M).card ^ S.card := by
  have hc := Fintype.card_le_of_injective _ (eval_inj hd)
  simpa only [Fintype.card_fun, Fintype.card_coe] using hc

theorem realize (hd : Determines M S)
    (hc : (singular M).card = (targets M).card ^ S.card)
    (v : X → X) (hv : ∀ a ∈ S, v a ∈ targets M) :
    ∃ f ∈ singular M, ∀ a ∈ S, f a = v a := by
  have hb : Function.Bijective (evaluate M S) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨eval_inj hd,?_⟩
    simpa only [Fintype.card_fun, Fintype.card_coe] using hc
  obtain ⟨f,hf⟩ := hb.surjective (fun a => ⟨v a.val,hv _ a.property⟩)
  exact ⟨f.val,f.property,fun a ha => congrArg Subtype.val (congrFun hf ⟨a,ha⟩)⟩

/-- Prescribe the values at two different sources. Commutation at the
second source turns the value at the first into a preimage of z. -/
theorem kills_targets (hM : Comm M) (hfix : ∀ f ∈ M, f z = z)
    (hz : z ∈ targets M) (hd : Determines M S)
    (hc : (singular M).card = (targets M).card ^ S.card) (hs : 2 ≤ S.card)
    (hf : f ∈ singular M) (y : X) (hy : y ∈ targets M) : f y = z := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
  obtain ⟨g,hg,hg'⟩ := realize hd hc (fun x => if x = a then y else z) (by
    intro x _
    by_cases he : x = a
    · simpa only [he,ite_true] using hy
    · simpa only [he,ite_false] using hz)
  have hga : g a = y := by simpa only [ite_true] using hg' a ha
  have hgb : g b = z := by simpa only [ite_eq_right hab.symm] using hg' b hb
  obtain ⟨k,hk,hk'⟩ := realize hd hc (fun _ => f a) (fun _ _ => singular_value hf a)
  have hm := (mem_singular.mp hg).1
  have hn := (mem_singular.mp hk).1
  calc
    f y = f (g a) := by rw [hga]
    _ = g (f a) := congrFun (hM _ (mem_singular.mp hf).1 _ hm) a
    _ = g (k b) := by rw [hk' b hb]
    _ = k (g b) := congrFun (hM _ hm _ hn) b
    _ = z := by rw [hgb,hfix _ hn]

theorem null_of_eq (hM : Comm M) (hid : id ∈ M)
    (hfix : ∀ f ∈ M, f z = z) (hz : z ∈ targets M)
    (htr : ∀ u ∈ units M, u = id) (hd : Determines M (targets M)ᶜ)
    (hc : (singular M).card = (targets M).card ^ (targets M)ᶜ.card)
    (hs : 2 ≤ (targets M)ᶜ.card) : NullFamily M (targets M) z := by
  intro f
  constructor
  · intro hf
    by_cases hb : Function.Bijective f
    · exact .inl (htr _ (mem_filter.mpr ⟨hf,hb⟩))
    have hn := mem_singular.mpr ⟨hf,hb⟩
    exact .inr ⟨singular_value hn, kills_targets hM hfix hz hd hc hs hn⟩
  · rintro (rfl | ⟨hv,hk⟩)
    · exact hid
    obtain ⟨g,hg,he⟩ := realize hd hc f (fun x _ => hv x)
    have h : f = g := by
      funext x
      by_cases hx : x ∈ targets M
      · exact (hk _ hx).trans (kills_targets hM hfix hz hd hc hs hg x hx).symm
      · exact (he x (mem_compl.mpr hx)).symm
    exact h.symm ▸ (mem_singular.mp hg).1

end IdealCase

open IdealCase in
theorem ideal_case {X : Type} [Fintype X] [DecidableEq X]
    (M : Finset (X → X)) (hM : Comm M) (hclosed : Closed M) (hid : id ∈ M)
    (hn : 3 ≤ Fintype.card X) (z : X) (hfix : ∀ f ∈ M, f z = z)
    (hsing : ∀ f ∈ M, ¬Function.Bijective f → ∀ x, f x = x → x = z)
    (hU : (units M).card ≤ 2^(Fintype.card X - 2))
    (hN : ∃ f ∈ M, ¬Function.Bijective f)
    (arith : Arithmetic (Fintype.card X)) : Conclusion M := by
  have hd := determined hM hclosed hid hfix hsing
  have hcard := split_card M
  have hr := card_le_univ (targets M)
  have hc := card_compl (targets M)
  by_cases htr : ∀ u ∈ units M, u = id
  · have hu : (units M).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨id,?_⟩
      ext u
      rw [mem_singleton]
      exact ⟨htr u, fun e => e.symm ▸ (show id ∈ units M from
        mem_filter.mpr ⟨hid,Function.bijective_id⟩)⟩
    have hnle := count_le hd
    rw [hc] at hnle
    have hpow := arith.pow_le _ _ hr
    have hnull := arith.null_le
    refine ⟨by omega,?_⟩
    intro heq
    have hlarge : ¬Fintype.card X ≤ 6 := by
      intro h
      have hlt := arith.null_lt h
      omega
    have hmax : (targets M).card ^ (Fintype.card X - (targets M).card) =
        xi (Fintype.card X) := by omega
    have hs : 2 ≤ (targets M)ᶜ.card := by
      rw [hc]
      exact arith.gap _ hr hmax (by omega)
    have hfull : (singular M).card = (targets M).card ^ (targets M)ᶜ.card := by
      rw [hc]
      omega
    obtain ⟨f,hf,hf'⟩ := hN
    have hz : z ∈ targets M := mem_targets.mpr
      ⟨f,mem_singular.mpr ⟨hf,hf'⟩,z,hfix _ hf⟩
    rw [Shape, ite_eq_right hlarge]
    exact ⟨targets M,z,hz,hmax,null_of_eq hM hid hfix hz htr hd hfull hs⟩
  · have hex : ∃ u ∈ units M, u ≠ id := by
      by_contra h
      exact htr (fun u hu => by
        by_contra he
        exact h ⟨u,hu,he⟩)
    obtain ⟨u,hu,hne⟩ := hex
    obtain ⟨a,ha,hd'⟩ := erase_source hM hclosed hid hd hu hne
    have hnle := count_le hd'
    have hpos : 0 < (targets M)ᶜ.card := card_pos.mpr ⟨a,ha⟩
    have herase : ((targets M)ᶜ.erase a).card = Fintype.card X - 1 - (targets M).card := by
      rw [card_erase_of_mem ha]
      omega
    rw [herase] at hnle
    have hpow := arith.pow_le (Fintype.card X - 1) (targets M).card (by omega)
    have hshift := arith.shifted
    have hlt : M.card < bound (Fintype.card X) := by omega
    exact ⟨hlt.le,fun he => (hlt.ne he).elim⟩

end CommutingTransformations
end
