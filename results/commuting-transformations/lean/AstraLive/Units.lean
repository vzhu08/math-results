import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem strict_size (k : ℕ) (hk : 3 ≤ k) : k < 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show k+1-1 = (k-1)+1 by omega, pow_succ]
    omega

omit [Fintype X] in
/-- In one orbit the value at a representative determines all values.
Removing that orbit leaves a smaller invariant set for each fiber. -/
private theorem orbit_count (U : Finset (X → X)) (hc : Comm U) (hm : Closed U)
    (hi : id ∈ U) (hb : ∀ f ∈ U, Function.Bijective f)
    (s : Finset X) (hs : ∀ f ∈ U, ∀ x ∈ s, f x ∈ s)
    (V : Finset (X → X)) (hv : V ⊆ U)
    (ha : ∀ f ∈ V, ∀ g ∈ V, ∀ y ∉ s, f y = g y) :
    V.card ≤ 2^(s.card-1) ∧ (3 ≤ s.card → V.card < 2^(s.card-1)) := by
  induction s using Finset.strongInductionOn generalizing V with
  | _ s ih =>
  by_cases h : s.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h] at ha ⊢
    simp only [card_empty, Nat.zero_sub, pow_zero]
    exact ⟨card_le_one.mpr fun f hf g hg => funext fun y => ha f hf g hg y (by simp),
      fun hh => by omega⟩
  obtain ⟨x,hx⟩ := h
  let T := U.image (fun f => f x)
  have hxT : x ∈ T := mem_image.mpr ⟨id, hi, rfl⟩
  have ht : T ⊆ s := by
    intro y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact hs f hf _ hx
  have ht0 := card_pos.mpr (show T.Nonempty from ⟨x,hxT⟩)
  have hle := card_le_card ht
  have hsmall : s \ T ⊂ s :=
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hxT⟩
  have hrest : ∀ f ∈ U, ∀ y ∈ s \ T, f y ∈ s \ T := by
    intro f hf y hy
    have he : T.image f = T := by
      refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ (hb f hf).1).ge
      intro a h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨f ∘ g,hm f hf g hg,rfl⟩
    obtain ⟨hys,hyt⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨hs f hf y hys,fun h => ?_⟩
    rw [← he] at h
    obtain ⟨a,ha,heq⟩ := mem_image.mp h
    exact hyt ((hb f hf).1 heq ▸ ha)
  have hcount : V.card ≤ 2^((s \ T).card-1) * T.card := by
    refine card_le_mul_card_image_of_maps_to (f := fun f => f x)
      (fun f hf => mem_image.mpr ⟨f,hv hf,rfl⟩) _ ?_
    intro b _
    refine (ih _ hsmall hrest _ ((filter_subset _ _).trans hv) ?_).1
    intro f hf g hg y hy
    obtain ⟨hf,hfx⟩ := mem_filter.mp hf
    obtain ⟨hg,hgx⟩ := mem_filter.mp hg
    by_cases hn : y ∈ s
    · have hyt : y ∈ T := by
        by_contra h
        exact hy (mem_sdiff.mpr ⟨hn,h⟩)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hyt
      exact (congrFun (hc f (hv hf) u hu) x).trans
        ((congrArg u (hfx.trans hgx.symm)).trans (congrFun (hc u hu g (hv hg)) x))
    · exact ha f hf g hg y hn
  rw [card_sdiff_of_subset ht] at hcount
  have htwo : T.card ≤ 2^(T.card-1) := by
    have := Nat.lt_two_pow_self (n := T.card-1)
    omega
  by_cases heq : T.card = s.card
  · rw [heq, Nat.sub_self, Nat.zero_sub, pow_zero, one_mul] at hcount
    rw [heq] at htwo
    exact ⟨hcount.trans htwo,fun hl => hcount.trans_lt (strict_size _ hl)⟩
  have htot := hcount.trans (Nat.mul_le_mul_left _ htwo)
  rw [← pow_add, show s.card-T.card-1+(T.card-1) = s.card-2 by omega] at htot
  have hp : 1 ≤ 2^(s.card-2) := Nat.pow_pos (by decide)
  rw [show s.card-1 = (s.card-2)+1 by omega,pow_succ]
  exact ⟨by omega,fun _ => by omega⟩

theorem unit_bound (M : Finset (X → X)) (hc : Comm M) (hm : Closed M) (hi : id ∈ M) :
    (3 ≤ Fintype.card X → (units M).card < 2^(Fintype.card X-1)) ∧
    (∀ z : X, (∀ f ∈ M, f z = z) → (units M).card ≤ 2^(Fintype.card X-2)) := by
  have sub : units M ⊆ M := filter_subset _ _
  have bi : ∀ f ∈ units M, Function.Bijective f := fun f hf => (mem_filter.mp hf).2
  have co : Comm (units M) := fun f hf g hg => hc _ (sub hf) _ (sub hg)
  have cl : Closed (units M) := fun f hf g hg =>
    mem_filter.mpr ⟨hm _ (sub hf) _ (sub hg),(bi f hf).comp (bi g hg)⟩
  have hid : id ∈ units M := mem_filter.mpr ⟨hi,Function.bijective_id⟩
  have count := orbit_count (units M) co cl hid bi
  constructor
  · simpa only [card_univ] using (count univ (by simp) _ Subset.rfl (by simp)).2
  intro z hz
  have hin : ∀ f ∈ units M, ∀ x ∈ univ.erase z, f x ∈ univ.erase z := by
    intro f hf x hx
    refine mem_erase.mpr ⟨fun h => (mem_erase.mp hx).1 ?_, mem_univ _⟩
    exact (bi f hf).1 (h.trans (hz f (sub hf)).symm)
  have hs := (count _ hin _ Subset.rfl (by
    intro f hf g hg y hy
    have he : y = z := by simpa using hy
    rw [he, hz _ (sub hf), hz _ (sub hg)])).1
  rwa [card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub] at hs

end CommutingTransformations
