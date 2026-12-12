module

public import Atoms.Tower
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
namespace Atoms
open Cardinal

theorem periodic_unique (a b : Word) {x y : Bits} (p : 0 < b.length)
    (h : ∀ n, Fits (a ++ copies b n) x) (g : ∀ n, Fits (a ++ copies b n) y) : x = y := by
  refine Cofinal.unique (w := fun n => a ++ copies b n) ⟨h, fun k => ⟨k,?_⟩⟩ g
  simp only [copies_length,List.length_append]
  have := Nat.le_mul_of_pos_right k p
  omega

theorem bits_size : #Bits = 𝔠 := by
  change #(ℕ → Bool) = _
  simp only [mk_arrow,mk_nat,mk_bool,lift_id]
  exact two_power_aleph0

private abbrev Code (T : Type) := (Word × Word) ⊕ (T × Machine)

private def Names {T : Type} (s : T → Bits) (x : Bits) : Code T → Prop
  | .inl (a,b) => 0 < b.length ∧ ∀ n, Fits (a ++ copies b n) x
  | .inr (i,M) => Produces (emit M) (s i) x

private theorem names_unique {T : Type} {s : T → Bits} {x y : Bits}
    {c : Code T} (h : Names s x c) (k : Names s y c) : x = y := by
  rcases c with ⟨a,b⟩ | ⟨i,M⟩
  · exact periodic_unique a b h.1 h.2 k.2
  · exact Produces.unique h k

theorem maps_self (x : Bits) : Maps x x := by
  let d : Delta Unit := fun _ b => ((),[b])
  have f (w : Word) : out d () w = w := by
    induction w with
    | nil => rfl
    | cons a v ih => simp only [out,d,ih,List.singleton_append]
  obtain ⟨M,hM⟩ := realize d ()
  refine ⟨M,fun w hw => by rw [hM,f]; exact hw,fun k => ?_⟩
  refine ⟨List.ofFn (fun i : Fin k => x i),?_,by rw [hM,f,List.length_ofFn]⟩
  intro i hi
  simp

/-- No family of fewer than continuum many streams even covers all atom
degrees by downward cones. This also avoids any given countable class. -/
theorem avoid {T : Type} (s : T → Bits) (hT : #T < 𝔠) :
    ∃ x : Bits, Atom x ∧ ∀ i, ¬ Maps (s i) x := by
  classical
  obtain ⟨f,hf,g⟩ := family
  by_contra fail
  have exists_code (z : Bits) : ∃ c, Names s (f z) c := by
    by_cases hp : Periodic (f z)
    · obtain ⟨a,b,p,g⟩ := hp
      exact ⟨.inl (a,b),p,g⟩
    · have h : ¬∀ i, ¬ Maps (s i) (f z) := fun h => fail ⟨_,⟨hp,g z⟩,h⟩
      obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨M,hM⟩ := not_not.mp hi
      exact ⟨.inr (i,M),hM⟩
  let code := fun z => (exists_code z).choose
  have inj : Function.Injective code := by
    intro a b h
    have k : Names s (f a) (code a) := (exists_code a).choose_spec
    rw [h] at k
    exact hf (names_unique k (exists_code b).choose_spec)
  have bound : #(Code T) < 𝔠 := by
    simp only [Code,mk_sum,mk_prod,lift_id]
    apply add_lt_of_lt aleph0_le_continuum
    · apply mul_lt_of_lt aleph0_le_continuum <;> exact mk_le_aleph0.trans_lt aleph0_lt_continuum
    · exact mul_lt_of_lt aleph0_le_continuum hT (mk_le_aleph0.trans_lt aleph0_lt_continuum)
  have h := mk_le_of_injective inj
  rw [bits_size] at h
  exact (not_lt_of_ge h) bound

/-- Any set of representatives for the atom degrees has size continuum.
The covering assumption only needs one direction of transducibility. -/
theorem continuum_atoms (R : Set Bits) (covers : ∀ x, Atom x → ∃ y ∈ R, Maps y x) :
    #R = 𝔠 := by
  refine le_antisymm ((mk_set_le R).trans_eq bits_size) (le_of_not_gt ?_)
  intro small
  obtain ⟨x,hx,bad⟩ := avoid (fun i : R => i.val) small
  obtain ⟨y,hy,m⟩ := covers x hx
  exact bad ⟨y,hy⟩ m

theorem beyond_countable (C : Set Bits) (hc : C.Countable) :
    ∃ x, Atom x ∧ x ∉ C := by
  let := hc.to_subtype
  obtain ⟨x,hx,bad⟩ := avoid (fun i : C => i.val) (mk_le_aleph0.trans_lt aleph0_lt_continuum)
  exact ⟨x,hx,fun p => bad ⟨x,p⟩ (maps_self x)⟩


/-- There are continuum many pairwise incomparable atom representatives
outside every family of size strictly less than the continuum. -/
theorem antichain (C : Set Bits) (hc : #C < 𝔠) :
    ∃ R : Set Bits, #R = 𝔠 ∧ (∀ x ∈ R, Atom x ∧ x ∉ C) ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬Maps x y := by
  classical
  let S : Set (Set Bits) := {R | (∀ x ∈ R, Atom x ∧ x ∉ C) ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬Maps x y}
  have z : ∃ R, Maximal (fun x => x ∈ S) R := by
    apply zorn_subset
    intro c cs chain
    refine ⟨⋃₀ c, ⟨?_,?_⟩,fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
      exact (cs hs).1 x hx
    · intro x hx y hy
      obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨t,ht,hy⟩ := Set.mem_sUnion.mp hy
      rcases chain.total hs ht with h|h
      · exact (cs ht).2 x (h hx) y hy
      · exact (cs hs).2 x hx y (h hy)
  obtain ⟨R,hR,maxR⟩ := z
  refine ⟨R,le_antisymm ((mk_set_le R).trans_eq bits_size) (le_of_not_gt ?_),hR⟩
  intro small
  have hsum : #(R ⊕ C) < 𝔠 := by
    simp only [mk_sum,lift_id]
    exact add_lt_of_lt aleph0_le_continuum small hc
  obtain ⟨x,hx,bad⟩ := avoid (Sum.elim (fun i : R => i.val) (fun i : C => i.val)) hsum
  have hr : x ∉ R := fun h => bad (.inl ⟨x,h⟩) (maps_self x)
  have hxc : x ∉ C := fun h => bad (.inr ⟨x,h⟩) (maps_self x)
  have ins : insert x R ∈ S := by
    constructor
    · rintro a (rfl|ha)
      · exact ⟨hx,hxc⟩
      · exact hR.1 a ha
    · rintro a (rfl|ha) b (rfl|hb) ne m
      · exact ne rfl
      · exact bad (.inl ⟨b,hb⟩) ((hx.2 b m).resolve_left (hR.1 b hb).1.1)
      · exact bad (.inl ⟨a,ha⟩) m
      · exact hR.2 a ha b hb ne m
  exact hr (maxR ins (Set.subset_insert _ _) (Set.mem_insert _ _))

end Atoms
