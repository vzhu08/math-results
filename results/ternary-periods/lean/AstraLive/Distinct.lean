import AstraLive.Reset

namespace Nussbaum

variable {G : Type} [AddCommGroup G] {n : ℕ} {F : G → Face n}
  {D : Set G} {H : AddSubgroup G} {g g' : G} {i : Fin n}

def Rigid (D : Set G) (H : AddSubgroup G) : Prop :=
  ∀ d a : G, a ∈ H → (∃ x ∈ H, d + x ∈ D) → d ∉ Full D H →
    (∀ x ∈ H, d + x ∈ D → d + x + a ∈ D) → a ∈ Period D

/-- If a last differing free bit is reset, the fixed member's neighbors in
the witnessing row are all neighbors of the free member. -/
theorem last_reset (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (rigid : Rigid D H) (ha : g' - g ∈ H) (hr : Reset F D H g i)
    (hfix : F g' i ≠ none)
    (hlast : ∀ j, i < j → (F g j = none ↔ F g' j = none)) : False := by
  obtain ⟨h, hd, hn, _, hf⟩ := hr.2
  apply hfix
  apply hr.1
  have eq : h - g' + (g' - g) = h - g := by abel
  apply rigid (h - g') _ ha
  · exact ⟨_, ha, by rwa [eq]⟩
  · intro hfull
    apply hn
    intro x hx
    rw [← eq, add_assoc]
    exact hfull _ (H.add_mem ha hx)
  intro x hx hdx
  have e : h - g' + x = h + x - g' := by abel
  have e' : h - g' + x + (g' - g) = h + x - g := by abel
  rw [e, ← hg] at hdx
  rw [e', ← hg]
  intro j a b ea eb
  by_contra ne
  have ho : Opp F H g h j :=
    ⟨a, b, ne, .of_eq ea, h + x, by simpa, eb⟩
  rcases le_or_gt j i with hj | hj
  · have hj' := hf j hj ho
    rw [ea] at hj'
    contradiction
  · have hne : F g' j ≠ none := fun h0 => by
      have h0' := (hlast j hj).mpr h0
      rw [ea] at h0'
      contradiction
    obtain ⟨c, ec⟩ := Option.ne_none_iff_exists'.mp hne
    exact ne (((hg g g').mpr (hD ha) j a c ea ec).trans (hdx j c b ec eb))

theorem shrink_inj (hg : Graph F D) (hD : (H : Set G) ⊆ D)
    (ht : Period D ≤ H) (he : Period (Full D H) = H) (rigid : Rigid D H)
    (inj : Function.Injective F) : Function.Injective (shrink F D H) := by
  classical
  intro g g' eq
  have ha := (graph_shrink hg hD ht).twins eq
  rw [he] at ha
  apply inj
  apply free_ext ((hg g g').mpr (hD ha))
  intro k
  by_contra hk
  let S := Finset.univ.filter fun j => ¬(F g j = none ↔ F g' j = none)
  have hn : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let i := S.max' hn
  have hne := (Finset.mem_filter.mp (show i ∈ S from S.max'_mem hn)).2
  have last (j : Fin n) (hj : i < j) : F g j = none ↔ F g' j = none := by
    by_contra ne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩
    exact hj.not_ge (Finset.le_max' S j hmem)
  have ee := congrFun eq i
  by_cases h : F g i = none
  · have hn' : F g' i ≠ none := fun h' => hne (iff_of_true h h')
    apply last_reset hg hD rigid ha _ hn' last
    by_contra no
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hn'
    rw [kept hb, shrink, ite_eq_right no, h] at ee
    contradiction
  · have h' : F g' i = none := Classical.byContradiction fun nh => hne (iff_of_false h nh)
    have ha' : g - g' ∈ H := by simpa using H.neg_mem ha
    apply last_reset hg hD rigid ha' _ h (fun j hj => (last j hj).symm)
    by_contra no
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
    rw [kept hb, shrink, ite_eq_right no, h'] at ee
    contradiction

end Nussbaum
