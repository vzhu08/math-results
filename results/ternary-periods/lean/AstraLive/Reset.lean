import AstraLive.Faces

namespace Nussbaum

variable {G : Type} [AddCommGroup G] {n : ℕ}

def Fixed (F : G → Face n) (H : AddSubgroup G) (g : G) (i : Fin n) (b : Bool) :=
  ∃ u, u - g ∈ H ∧ F u i = some b

def Opp (F : G → Face n) (H : AddSubgroup G) (g h : G) (i : Fin n) :=
  ∃ a b, a ≠ b ∧ Fixed F H g i a ∧ Fixed F H h i b

def Reset (F : G → Face n) (D : Set G) (H : AddSubgroup G) (g : G) (i : Fin n) :=
  (∀ t, t - g ∈ Period D → F t i = none) ∧
  ∃ h, h - g ∈ D ∧ h - g ∉ Full D H ∧ Opp F H g h i ∧
    ∀ j, j ≤ i → Opp F H g h j → F g j = none

open scoped Classical in
noncomputable def shrink (F : G → Face n) (D : Set G) (H : AddSubgroup G)
    (g : G) (i : Fin n) : Option Bool :=
  if Reset F D H g i then some (decide (Fixed F H g i true)) else F g i

variable {F : G → Face n} {D : Set G} {H : AddSubgroup G}
  {g h : G} {i : Fin n} {a b : Bool}

theorem Fixed.of_eq (e : F g i = some a) : Fixed F H g i a :=
  ⟨g, by simp, e⟩

theorem Fixed.unique (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (ha : Fixed F H g i a) (hb : Fixed F H g i b) : a = b := by
  obtain ⟨u, hu, ea⟩ := ha
  obtain ⟨v, hv, eb⟩ := hb
  have hvu : v - u ∈ H := by simpa using H.sub_mem hv hu
  exact (hg u v).mpr (hD hvu) i a b ea eb

theorem Opp.symm (p : Opp F H g h i) : Opp F H h g i := by
  obtain ⟨a, b, ne, ha, hb⟩ := p
  exact ⟨b, a, Ne.symm ne, hb, ha⟩

theorem Reset.free (hr : Reset F D H g i) : F g i = none :=
  hr.1 g (by simp)

theorem Reset.prescribe (hr : Reset F D H g i) (hg : Graph F D)
    (hD : (H : Set G) ⊆ D) (ha : Fixed F H g i a) :
    shrink F D H g i = some a := by
  classical
  rw [shrink, ite_eq_left hr]
  cases a
  · exact congrArg some (decide_eq_false fun h =>
      Bool.false_ne_true (ha.unique hg hD h))
  · exact congrArg some (decide_eq_true ha)

theorem kept (hfix : F g i = some a) : shrink F D H g i = some a := by
  rw [shrink, ite_eq_right (show ¬Reset F D H g i from fun hr => by
    have e := hr.free
    rw [hfix] at e
    contradiction)]
  exact hfix

theorem from_row (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (e : shrink F D H g i = some a) : Fixed F H g i a := by
  by_cases hr : Reset F D H g i
  · obtain ⟨_, _, _, ⟨b, _, _, hb, _⟩, _⟩ := hr.2
    rwa [← Option.some.inj ((hr.prescribe hg hD hb).symm.trans e)]
  · rw [shrink, ite_eq_right hr] at e
    exact .of_eq e

theorem unshrink {x : Vertex n} (hx : Fits (shrink F D H g) x) : Fits (F g) x :=
  fun i b hb => hx i b (kept hb)

theorem Full.reverse (hg : Graph F D) (hfull : h - g ∈ Full D H) :
    g - h ∈ Full D H := by
  intro x hx
  have eq : g - h + x = -(h - g + -x) := by abel
  rw [eq]
  exact hg.neg (hfull (-x) (H.neg_mem hx))

/-- The member of the other row that is fixed at i forces the entire
period class of g to be free at i. -/
theorem force_reset (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (ht : Period D ≤ H) (hd : h - g ∈ D) (hn : h - g ∉ Full D H)
    (ho : Opp F H g h i) (hb : F h i = some b)
    (first : ∀ j, j < i → Opp F H g h j → F g j = none)
    (hm : Meet (shrink F D H g) (shrink F D H h)) : False := by
  obtain ⟨u, v, ne, hu, hv⟩ := ho
  have ev : v = b := hv.unique hg hD (.of_eq hb)
  subst v
  have hfree : ∀ t, t - g ∈ Period D → F t i = none := by
    intro t hp
    cases he : F t i with
    | none => rfl
    | some a =>
      have ea := hu.unique hg hD ⟨t, ht hp, he⟩
      have mt := (hg.shift hp ((hg g h).mpr hd).symm).symm
      exact (ne (ea.trans (mt i a b he hb))).elim
  have hr : Reset F D H g i := by
    refine ⟨hfree, h, hd, hn, ⟨u, b, ne, hu, hv⟩, ?_⟩
    intro j hj hop
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact first j hj hop
    · exact hfree g (by simp)
  exact ne (hm i u b (hr.prescribe hg hD hu) (kept hb))

theorem graph_shrink (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (ht : Period D ≤ H) : Graph (shrink F D H) (Full D H) := by
  classical
  intro g h
  constructor
  · intro hm
    have hd := (hg g h).mp (fun i a b ha hb => hm i a b (kept ha) (kept hb))
    by_contra hn
    let S := Finset.univ.filter fun i =>
      Opp F H g h i ∧ (F g i ≠ none ∨ F h i ≠ none)
    have hS : S.Nonempty := by
      by_contra hem
      apply hn
      intro t ht'
      have e : h - g + t = h + t - g := by abel
      rw [e, ← hg]
      intro j a b ha hb
      by_contra ne
      have ho : Opp F H g h j :=
        ⟨a, b, ne, .of_eq ha, h + t, by simpa, hb⟩
      exact hem ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho, Or.inl (by simp [ha])⟩⟩
    let i := S.min' hS
    have first (j : Fin n) (hj : j < i) (hop : Opp F H g h j) :
        F g j = none ∧ F h j = none := by
      have hn' : ¬(F g j ≠ none ∨ F h j ≠ none) := by
        intro hf
        have inj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hop, hf⟩
        exact hj.not_ge (Finset.min'_le S j inj)
      exact ⟨Classical.byContradiction fun e => hn' (.inl e), Classical.byContradiction fun e => hn' (.inr e)⟩
    obtain ⟨ho, hh⟩ := (Finset.mem_filter.mp (show i ∈ S from S.min'_mem hS)).2
    rcases hh with he | he
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp he
      apply force_reset hg hD ht ((hg h g).mp ((hg g h).mpr hd).symm)
        (fun hf => hn (Full.reverse hg hf)) ho.symm ha _ hm.symm
      exact fun j hj hjo => (first j hj hjo.symm).2
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp he
      exact force_reset hg hD ht hd hn ho hb (fun j hj hjo => (first j hj hjo).1) hm
  · intro hfull i a b ha hb
    obtain ⟨u, hu, ea⟩ := from_row hg hD ha
    obtain ⟨v, hv, eb⟩ := from_row hg hD hb
    have hvu : v - u ∈ D := by
      have e : v - u = h - g + ((v - h) - (u - g)) := by abel
      rw [e]
      exact hfull _ (H.sub_mem hv hu)
    exact (hg u v).mpr hvu i a b ea eb

end Nussbaum
