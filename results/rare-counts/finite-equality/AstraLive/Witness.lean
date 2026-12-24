import AstraLive.Transitions
import AstraLive.Coordinate
import AstraLive.Harris
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

def MinimalExit {k : ℕ} (F : List Bool → Level k) (v : List Bool) : Prop :=
  F v ≠ .bottom ∧ ∀ j : ℕ, j < v.length → atDefault false j v = true →
    F (insertAt j false (removeAt j v)) = .bottom

noncomputable def witnessEvent {k : ℕ} (F : List Bool → Level k) (i : Fin k) : Event :=
  fun u => by
    classical
    exact decide (∃ v, List.Forall₂ (· ≤ ·) v u ∧ MinimalExit F v ∧ F v = .branch i)

theorem witness_cover (k n : ℕ) (F : List Bool → Level k)
    (hm : ∀ u v, List.Forall₂ (· ≤ ·) u v → Level.rel (F u) (F v))
    (hb : F (List.replicate n false) = .bottom)
    (hj : ∀ j, j < n → ∀ u : List Bool, u.length+1 = n →
      F (insertAt j false u) = .bottom → F (insertAt j true u) ≠ .top) :
    (∀ u : List Bool, u.length = n →
      (F u = .bottom ↔ ∀ i, witnessEvent F i u = false)) ∧
    (∀ u : List Bool, u.length = n → ∀ i, F u = .branch i →
      ∀ j, j ≠ i → witnessEvent F j u = false) := by
  classical
  have hrefl : ∀ v : List Bool, List.Forall₂ (· ≤ ·) v v := by
    intro v
    induction v with
    | nil => exact .nil
    | cons b v ih => exact .cons le_rfl ih
  have htrans : ∀ a b c : List Bool, List.Forall₂ (· ≤ ·) a b →
      List.Forall₂ (· ≤ ·) b c → List.Forall₂ (· ≤ ·) a c := by
    intro a b c hab
    induction hab generalizing c with
    | nil =>
        intro h
        cases h
        exact .nil
    | cons hxy htail ih =>
        intro h
        cases h with
        | cons hyz hrest => exact .cons (le_trans hxy hyz) (ih _ hrest)
  have hcount : ∀ (j : ℕ) (w : List Bool),
      (insertAt j false w).count true = w.count true := by
    intro j w
    induction j generalizing w with
    | zero => simp [insertAt, List.count_cons]
    | succ j ih =>
        cases w with
        | nil => simp [insertAt, List.count_cons]
        | cons b w =>
            simp only [insertAt, List.count_cons, ih]
  have hcoord : ∀ v : List Bool, v ≠ List.replicate v.length false →
      ∃ j, j < v.length ∧ atDefault false j v = true := by
    intro v
    induction v with
    | nil =>
        intro h
        exact (h rfl).elim
    | cons b v ih =>
        intro h
        cases b with
        | true => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
        | false =>
            have hn : v ≠ List.replicate v.length false := by
              intro he
              apply h
              simp only [List.length_cons, List.replicate_succ]
              exact congrArg (List.cons false) he
            obtain ⟨j, hj', he⟩ := ih hn
            exact ⟨j + 1, Nat.succ_lt_succ hj', he⟩
  constructor
  · intro u hu
    constructor
    · intro h i
      unfold witnessEvent
      apply decide_eq_false
      rintro ⟨v, hv, _, he⟩
      have hr := hm v u hv
      rw [he, h] at hr
      exact hr
    · intro h
      by_contra hn
      let P : ℕ → Prop := fun m =>
        ∃ v : List Bool, List.Forall₂ (· ≤ ·) v u ∧
          F v ≠ .bottom ∧ v.count true = m
      have hex : ∃ m, P m := ⟨u.count true, u, hrefl u, hn, rfl⟩
      obtain ⟨v, hv, hvb, hvc⟩ := Nat.find_spec hex
      have hvl : v.length = n := hv.length_eq.trans hu
      have hmin : MinimalExit F v := by
        refine ⟨hvb, ?_⟩
        intro j hj' ht
        obtain ⟨hr, _, _, _, hc⟩ := coordinate_restore v j hj'
        rw [ht] at hr hc
        have ho := insert_ordered j false true (removeAt j v)
          (removeAt j v) (by decide) (hrefl _)
        rw [hr] at ho
        by_contra hw
        have hlt : (insertAt j false (removeAt j v)).count true <
            Nat.find hex := by
          rw [hcount, ← hvc, hc]
          simp
        exact Nat.find_min hex hlt
          ⟨_, htrans _ _ _ ho hv, hw, rfl⟩
      have hne : v ≠ List.replicate v.length false := by
        intro he
        rw [hvl] at he
        exact hvb (he.symm ▸ hb)
      obtain ⟨j, hj', ht⟩ := hcoord v hne
      obtain ⟨hr, hl, _, _, _⟩ := coordinate_restore v j hj'
      rw [ht] at hr
      have hnt := hj j (by omega) (removeAt j v) (hl.trans hvl)
        (hmin.2 j hj' ht)
      rw [hr] at hnt
      cases he : F v with
      | bottom => exact hvb he
      | top => exact hnt he
      | branch i =>
          have hi := h i
          unfold witnessEvent at hi
          exact (of_decide_eq_false hi) ⟨v, hv, hmin, he⟩
  · intro u _ i hi j hji
    unfold witnessEvent
    apply decide_eq_false
    rintro ⟨v, hv, _, he⟩
    have hr := hm v u hv
    rw [he, hi] at hr
    exact hji hr

end StrongFKG
