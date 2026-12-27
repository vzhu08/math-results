import AstraLive.Walk
import AstraLive.Fast

namespace SmartGame.Cert

/-- Every set bit expresses a weak priority comparison. Equal-priority
choices need no tie convention. -/
def Agrees (π : Priority) (R : Nat) : Prop :=
  ∀ i k, k ∈ jumps → (view R i).testBit (slot k) = true →
    π (kind k) ≤ π (kind (pick i))

private theorem table (i : Nat) :
    pick i ∈ jumps ∧ addr i = slot (pick i) ∧
    ∀ k ∈ jumps, (view initial i).testBit (slot k) = true →
      kind k = kind (pick i) := by
  have all : ∀ j ∈ List.range 76, pick j ∈ jumps ∧ addr j = slot (pick j) ∧
      ∀ k ∈ jumps, (view initial j).testBit (slot k) = true →
        kind k = kind (pick j) := by
    decide +kernel
  simpa only [pick, addr, view, label, row, Nat.mod_mod] using
    all (i % 76) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))

theorem agree_initial (π : Priority) : Agrees π initial := by
  intro i k hk he
  rw [(table i).2.2 k hk he]

theorem covers {π : Priority} {R i : Nat} {xs : List Nat} (hr : Agrees π R)
    (hbest : ∀ j ∈ xs, π (kind (pick j)) ≤ π (kind (pick i))) {k : Jump} (hk : k ∈ jumps)
    (hx : (unionRows R xs).testBit (slot k) = true) :
    π (kind k) ≤ π (kind (pick i)) := by
  obtain ⟨j,hj,he⟩ := covered_by hx
  exact (hr j k hk he).trans (hbest j hj)

theorem agree_more {π : Priority} {R i : Nat} {xs : List Nat} (hr : Agrees π R)
    (hbest : ∀ j ∈ xs, π (kind (pick j)) ≤ π (kind (pick i))) :
    Agrees π (extend R i (unionRows R xs)) := by
  intro j k hk he
  have ha : addr i < 256 := Nat.lt_succ_of_le Nat.and_le_right
  have hj : label j < 12 := Nat.mod_lt _ (by decide)
  rw [view, extend, spread_row _ _ _ _ ha hj, Nat.testBit_or, Bool.or_eq_true] at he
  rcases he with he | he
  · exact hr j k hk he
  split at he
  next hit =>
    rw [Nat.testBit_and, Bool.and_eq_true] at he
    rw [(table i).2.1] at hit
    exact (covers hr hbest hk he.1).trans (hr j _ (table i).1 hit)
  next => simp at he

theorem chosen_step {π : Priority} {R i p : Nat} {xs : List Nat} (hr : Agrees π R)
    (hi : i ∈ xs) (hbest : ∀ j ∈ xs, π (kind (pick j)) ≤ π (kind (pick i)))
    (h : valid (active p) xs (unionRows R xs) = true) :
    Step π p (after p (pick i)) := by
  rw [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hm := h.2 i hi
  rw [(table i).2.1] at hm
  refine ⟨pick i, (active_iff p _ (table i).1).mp hm, rfl, ?_⟩
  intro k hk
  have hj : k ∈ jumps := (List.mem_filter.mp hk).1
  have hbit := (active_iff p k hj).mpr hk
  rw [← h.1, Nat.testBit_and, Bool.and_eq_true] at hbit
  exact covers hr hbest hj hbit.2

end SmartGame.Cert
