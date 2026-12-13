import AstraLive.Model

/-! A direct equivalence on independent vertex sets gives the recurrence.
The empty spine omits its (empty) tip in its only selection. -/

namespace Spine

def omits (G : Marked) (s : Set G.V) := ∀ v ∈ G.tip, v ∉ s

abbrev withoutTip (G : Marked) := {s : selections G // omits G s.val}
abbrev withTip (G : Marked) := {s : selections G // ¬omits G s.val}

private theorem independent_iff (G : Marked) (s : Set G.V) :
    G.graph.IsIndepSet s ↔ ∀ v ∈ s, ∀ u ∈ s, ¬G.graph.Adj v u := by
  rw [SimpleGraph.isIndepSet_iff]
  exact ⟨fun h _ hv _ hu a ↦ h hv hu a.ne a, fun h v hv u hu _ ↦ h v hv u hu⟩

variable (G : Marked) (a : ℕ)

private abbrev New := Option (Fin a ⊕ G.V)

private def old (s : Set (New G a)) : Set G.V := {v | some (Sum.inr v) ∈ s}

private def leaf (s : Set (New G a)) : Set (Fin a) := {i | some (Sum.inl i) ∈ s}

private def assemble (b : Prop) (p : Set (Fin a)) (s : Set G.V) : Set (New G a) :=
  {x | match x with
    | none => b
    | some (.inl i) => i ∈ p
    | some (.inr v) => v ∈ s}

private theorem free_iff (s : Set (New G a)) :
    omits (grow a G) s ↔ none ∉ s := by
  change (∀ v ∈ ({none} : Set (New G a)), v ∉ s) ↔ _
  simp

private theorem split_iff (s : Set (New G a)) :
    (grow a G).graph.IsIndepSet s ↔ G.graph.IsIndepSet (old G a s) ∧
      (none ∈ s → (∀ i, i ∉ leaf G a s) ∧ omits G (old G a s)) := by
  refine (independent_iff (grow a G) s).trans ?_
  rw [independent_iff G]
  change (∀ v ∈ s, ∀ u ∈ s, ¬(SimpleGraph.fromRel (links G a)).Adj v u) ↔ _
  constructor
  · intro h
    refine ⟨fun v hv u hu adj ↦ h (some (.inr v)) hv (some (.inr u)) hu ?_, ?_⟩
    · exact ⟨fun eq ↦ adj.ne (by simpa using eq), Or.inl adj⟩
    · intro hroot
      exact ⟨fun i hi ↦ h none hroot (some (.inl i)) hi
        ⟨by simp, Or.inl trivial⟩, fun v hv hmem ↦
          h none hroot (some (.inr v)) hmem ⟨by simp, Or.inl hv⟩⟩
  · rintro ⟨ho, ht⟩
    have h : ∀ v ∈ s, ∀ u ∈ s, ¬links G a v u := by
      rintro (_ | (i | v)) hv (_ | (j | u)) hu hl
      all_goals simp only [links] at hl
      · exact (ht hv).1 j hu
      · exact (ht hv).2 u hl hu
      · exact ho v hv u hu hl
    rintro v hv u hu ⟨_, huv | huv⟩
    · exact h v hv u hu huv
    · exact h u hu v hv huv

private def restEquiv : withoutTip (grow a G) ≃ (Set (Fin a) × selections G) where
  toFun s := (leaf G a s.val.val, ⟨old G a s.val.val, ((split_iff G a _).mp s.val.property).1⟩)
  invFun p := ⟨⟨assemble G a False p.1 p.2.val, (split_iff G a _).mpr
    ⟨p.2.property, fun h ↦ False.elim h⟩⟩, (free_iff G a _).mpr id⟩
  left_inv s := by
    have hn := (free_iff G a _).mp s.property
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    rintro (_ | (i | v))
    · exact iff_of_false id hn
    · exact Iff.rfl
    · exact Iff.rfl
  right_inv _ := rfl

private theorem root_selected (s : withTip (grow a G)) :
    none ∈ (s.val.val : Set (New G a)) := by
  by_contra hn
  exact s.property ((free_iff G a _).mpr hn)

private def takeEquiv : withTip (grow a G) ≃ withoutTip G where
  toFun s :=
    let h := (split_iff G a _).mp s.val.property
    ⟨⟨old G a s.val.val, h.1⟩, (h.2 (root_selected G a s)).2⟩
  invFun s := ⟨⟨assemble G a True ∅ s.val.val, (split_iff G a _).mpr
    ⟨s.val.property, fun _ ↦ ⟨fun _ ↦ id, s.property⟩⟩⟩,
      fun h ↦ (free_iff G a _).mp h trivial⟩
  left_inv s := by
    have hn := root_selected G a s
    have hf := (((split_iff G a _).mp s.val.property).2 hn).1
    apply Subtype.ext
    apply Subtype.ext
    apply Set.ext
    rintro (_ | (i | v))
    · exact iff_of_true trivial hn
    · exact iff_of_false id (hf i)
    · exact Iff.rfl
  right_inv _ := rfl

theorem omit_card :
    Nat.card (withoutTip (grow a G)) = 2 ^ a * Nat.card (selections G) := by
  rw [Nat.card_congr (restEquiv G a), Nat.card_prod]
  simp [Fintype.card_set]

theorem select_card : Nat.card (selections (grow a G)) =
    2 ^ a * Nat.card (selections G) + Nat.card (withoutTip G) := by
  classical
  let p := fun s : selections (grow a G) => omits (grow a G) s.val
  rw [← Nat.card_congr (Equiv.sumCompl p), Nat.card_sum]
  exact congrArg₂ Nat.add (omit_card G a) (Nat.card_congr (takeEquiv G a))

noncomputable def pair (l : List ℕ) : ℕ × ℕ :=
  (count l, Nat.card (withoutTip (caterpillar l)))

def step (a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (2^a * p.1 + p.2, 2^a * p.1)

theorem pair_nil : pair [] = (1,1) := by
  have h : start.graph.IsIndepSet ∅ := by simp [SimpleGraph.isIndepSet_iff]
  have h0 : ∀ s : Set start.V, s = ∅ := fun s ↦
    Set.ext fun v ↦ Empty.elim v
  apply Prod.ext
  · change Nat.card (selections start) = 1
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨∅, h⟩, fun s ↦ Subtype.ext (h0 s.val)⟩
  · change Nat.card (withoutTip start) = 1
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨⟨∅, h⟩, fun v ↦ Empty.elim v⟩, fun s ↦ Subtype.ext (Subtype.ext (h0 s.val.val))⟩

theorem pair_cons (l : List ℕ) : pair (a :: l) = step a (pair l) :=
  Prod.ext (select_card (caterpillar l) a) (omit_card (caterpillar l) a)

end Spine
