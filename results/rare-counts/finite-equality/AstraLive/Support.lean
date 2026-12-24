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

theorem influence_witness (n j : ℕ) (W : List Bool → Prop) (A : Event)
    (hA : ∀ u : List Bool, u.length = n →
      (A u = true ↔ ∃ v, List.Forall₂ (· ≤ ·) v u ∧ W v))
    (hi : influential n A j) :
    j < n ∧ ∃ v : List Bool, v.length = n ∧ W v ∧ atDefault false j v = true := by
  have aux : ∀ (m i : ℕ) (B : Event), influential m B i →
      i < m ∧ ∃ u : List Bool, u.length + 1 = m ∧
        B (insertAt i false u) ≠ B (insertAt i true u) := by
    intro m
    induction m with
    | zero =>
        intro i B h
        simp [influential] at h
    | succ m ih =>
        intro i B h
        cases i with
        | zero =>
            rw [influential] at h
            obtain ⟨u, hu, hd⟩ := h
            exact ⟨Nat.zero_lt_succ _, u, congrArg Nat.succ hu, hd⟩
        | succ i =>
            rw [influential] at h
            rcases h with h | h
            · obtain ⟨hi', u, hu, hd⟩ :=
                ih i (fun x => B (false :: x)) h
              exact ⟨Nat.succ_lt_succ hi', false :: u, congrArg Nat.succ hu, hd⟩
            · obtain ⟨hi', u, hu, hd⟩ :=
                ih i (fun x => B (true :: x)) h
              exact ⟨Nat.succ_lt_succ hi', true :: u, congrArg Nat.succ hu, hd⟩
  have hlen : ∀ (i : ℕ) (b : Bool) (u : List Bool),
      (insertAt i b u).length = u.length + 1 := by
    intro i
    induction i with
    | zero => intro b u; rfl
    | succ i ih =>
        intro b u
        cases u with
        | nil => rfl
        | cons x xs => exact congrArg Nat.succ (ih b xs)
  have transfer : ∀ (i : ℕ) (u v : List Bool) (b c : Bool),
      i ≤ u.length →
      List.Forall₂ (· ≤ ·) v (insertAt i b u) →
      atDefault false i v = false →
      List.Forall₂ (· ≤ ·) v (insertAt i c u) := by
    intro i
    induction i with
    | zero =>
        intro u v b c _ hv hf
        simp only [insertAt] at hv ⊢
        cases hv with
        | cons h ht =>
            simp only [atDefault] at hf
            exact .cons (by rw [hf]; cases c <;> decide) ht
    | succ i ih =>
        intro u v b c hi' hv hf
        cases u with
        | nil => simp at hi'
        | cons x xs =>
            simp only [insertAt] at hv ⊢
            cases hv with
            | cons h ht =>
                exact .cons h (ih xs _ b c (Nat.le_of_succ_le_succ hi') ht hf)
  obtain ⟨hj, u, hu, hd⟩ := aux n j A hi
  refine ⟨hj, ?_⟩
  have hj' : j ≤ u.length := by omega
  have hl : ∀ b : Bool, (insertAt j b u).length = n :=
    fun b => (hlen j b u).trans hu
  have hex : ∃ b c : Bool, A (insertAt j b u) = true ∧
      A (insertAt j c u) ≠ true := by
    cases h₀ : A (insertAt j false u) with
    | false =>
        refine ⟨true, false, ?_, by simp [h₀]⟩
        cases h₁ : A (insertAt j true u) with
        | false => exact (hd (h₀.trans h₁.symm)).elim
        | true => rfl
    | true =>
        exact ⟨false, true, h₀, fun h => hd (h₀.trans h.symm)⟩
  obtain ⟨b, c, hb, hc⟩ := hex
  obtain ⟨v, hv, hw⟩ := (hA _ (hl b)).mp hb
  refine ⟨v, hv.length_eq.trans (hl b), hw, ?_⟩
  cases hf : atDefault false j v with
  | false =>
      exact (hc ((hA _ (hl c)).mpr
        ⟨v, transfer j u v b c hj' hv hf, hw⟩)).elim
  | true => rfl

end StrongFKG
