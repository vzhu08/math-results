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

noncomputable def avoid {k : ℕ} (A : Fin k → Event) (S : Finset (Fin k)) : Event :=
  fun u => decide (∀ i ∈ S, A i u = false)

private theorem influential_and_imp (n : ℕ) (A B : Event) (j : ℕ) :
    influential n (fun u => A u && B u) j →
      influential n A j ∨ influential n B j := by
  induction n generalizing A B j with
  | zero => simp [influential]
  | succ n ih =>
      cases j with
      | zero =>
          simp only [influential]
          rintro ⟨u, hu, hne⟩
          by_cases ha : A (false :: u) = A (true :: u)
          · right
            refine ⟨u, hu, ?_⟩
            intro hb
            exact hne (by rw [ha, hb])
          · exact Or.inl ⟨u, hu, ha⟩
      | succ j =>
          simp only [influential]
          intro h
          rcases h with h | h
          · rcases ih (fun u => A (false :: u)) (fun u => B (false :: u)) j h with ha | hb
            · exact Or.inl (Or.inl ha)
            · exact Or.inr (Or.inl hb)
          · rcases ih (fun u => A (true :: u)) (fun u => B (true :: u)) j h with ha | hb
            · exact Or.inl (Or.inr ha)
            · exact Or.inr (Or.inr hb)

private theorem influential_not_imp (n : ℕ) (A : Event) (j : ℕ) :
    influential n (fun u => !(A u)) j → influential n A j := by
  induction n generalizing A j with
  | zero => simp [influential]
  | succ n ih =>
      cases j with
      | zero =>
          simp only [influential]
          rintro ⟨u, hu, hne⟩
          refine ⟨u, hu, ?_⟩
          intro he
          exact hne (by rw [he])
      | succ j =>
          simp only [influential]
          rintro (h | h)
          · exact Or.inl (ih (fun u => A (false :: u)) j h)
          · exact Or.inr (ih (fun u => A (true :: u)) j h)

private theorem not_influential_true (n j : ℕ) :
    ¬ influential n (fun _ => true) j := by
  induction n generalizing j with
  | zero => simp [influential]
  | succ n ih =>
      cases j with
      | zero => simp [influential]
      | succ j => simp [influential, ih j]

private theorem prob_true_event (ps : List ℝ) :
    prob ps (fun _ => true) = 1 := by
  induction ps with
  | nil => simp [prob]
  | cons p ps ih =>
      simp only [prob, ih]
      ring

private theorem prob_not_event (ps : List ℝ) (A : Event) :
    prob ps (fun u => !(A u)) = 1 - prob ps A := by
  induction ps generalizing A with
  | nil =>
      cases h : A [] <;> norm_num [prob, h]
  | cons p ps ih =>
      simp only [prob]
      rw [ih (fun u => A (false :: u)), ih (fun u => A (true :: u))]
      ring

private theorem avoid_empty_eq {k : ℕ} (A : Fin k → Event) :
    avoid A ∅ = fun _ => true := by
  funext u
  simp [avoid]

private theorem avoid_insert_eq {k : ℕ} (A : Fin k → Event)
    (i : Fin k) (S : Finset (Fin k)) :
    avoid A (insert i S) = fun u => (!(A i u)) && avoid A S u := by
  funext u
  cases h : A i u <;> simp [avoid, h]

private theorem influential_avoid_imp {k : ℕ} (A : Fin k → Event)
    (S : Finset (Fin k)) (n j : ℕ) :
    influential n (avoid A S) j →
      ∃ i ∈ S, influential n (A i) j := by
  induction S using Finset.induction_on with
  | empty =>
      rw [avoid_empty_eq]
      intro h
      exact False.elim (not_influential_true n j h)
  | @insert i S hi ih =>
      rw [avoid_insert_eq]
      intro h
      rcases influential_and_imp n (fun u => !(A i u)) (avoid A S) j h with h₁ | h₂
      · exact ⟨i, Finset.mem_insert_self i S, influential_not_imp n (A i) j h₁⟩
      · obtain ⟨l, hl, hli⟩ := ih h₂
        exact ⟨l, Finset.mem_insert_of_mem hl, hli⟩

theorem disjoint_event_product (ps : List ℝ) (A B : Event)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hd : ∀ j, ¬ (influential ps.length A j ∧ influential ps.length B j)) :
    prob ps (fun u => A u && B u) = prob ps A * prob ps B := by
  induction ps generalizing A B with
  | nil =>
      cases ha : A [] <;> cases hb : B [] <;>
        norm_num [prob, ha, hb]
  | cons p ps ih =>
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      let A0 : Event := fun u => A (false :: u)
      let A1 : Event := fun u => A (true :: u)
      let B0 : Event := fun u => B (false :: u)
      let B1 : Event := fun u => B (true :: u)
      have hd0 : ∀ j, ¬ (influential ps.length A0 j ∧
          influential ps.length B0 j) := by
        intro j h
        apply hd (j + 1)
        rw [List.length_cons, influential, influential]
        exact ⟨Or.inl h.1, Or.inl h.2⟩
      have hd1 : ∀ j, ¬ (influential ps.length A1 j ∧
          influential ps.length B1 j) := by
        intro j h
        apply hd (j + 1)
        rw [List.length_cons, influential, influential]
        exact ⟨Or.inr h.1, Or.inr h.2⟩
      have h0 := ih A0 B0 hps hd0
      have h1 := ih A1 B1 hps hd1
      have hsec (C : Event) (hc : ¬ influential (ps.length + 1) C 0) :
          prob ps (fun u => C (false :: u)) =
            prob ps (fun u => C (true :: u)) := by
        have he : ∀ u : List Bool, u.length = ps.length →
            C (false :: u) = C (true :: u) := by
          intro u hu
          by_contra hn
          apply hc
          rw [influential]
          exact ⟨u, hu, hn⟩
        exact (prob_order_equality ps (fun u => C (false :: u))
          (fun u => C (true :: u)) hps
          (fun u hu => (he u hu).le)).2.mpr he
      have hhead : ¬ (influential (ps.length + 1) A 0 ∧
          influential (ps.length + 1) B 0) := by
        simpa only [List.length_cons] using hd 0
      change (1 - p) * prob ps (fun u => A0 u && B0 u) +
          p * prob ps (fun u => A1 u && B1 u) =
        ((1 - p) * prob ps A0 + p * prob ps A1) *
          ((1 - p) * prob ps B0 + p * prob ps B1)
      rw [h0, h1]
      by_cases ha : influential (ps.length + 1) A 0
      · have hb : ¬ influential (ps.length + 1) B 0 :=
          fun h => hhead ⟨ha, h⟩
        have eb : prob ps B0 = prob ps B1 := hsec B hb
        rw [eb]
        ring
      · have ea : prob ps A0 = prob ps A1 := hsec A ha
        rw [ea]
        ring

theorem disjoint_avoidance (k : ℕ) (ps : List ℝ) (A : Fin k → Event)
    (S : Finset (Fin k)) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hd : ∀ i l, i ≠ l → ∀ j, ¬ (influential ps.length (A i) j ∧ influential ps.length (A l) j)) :
    prob ps (avoid A S) = ∏ i ∈ S, (1-prob ps (A i)) := by
  induction S using Finset.induction_on with
  | empty =>
      rw [avoid_empty_eq, prob_true_event, Finset.prod_empty]
  | @insert i S hi ih =>
      have hdis : ∀ j, ¬ (influential ps.length (fun u => !(A i u)) j ∧
          influential ps.length (avoid A S) j) := by
        intro j h
        have hai := influential_not_imp ps.length (A i) j h.1
        obtain ⟨l, hl, hal⟩ := influential_avoid_imp A S ps.length j h.2
        have hil : i ≠ l := by
          intro he
          exact hi (he ▸ hl)
        exact hd i l hil j ⟨hai, hal⟩
      rw [avoid_insert_eq, Finset.prod_insert hi,
        disjoint_event_product ps (fun u => !(A i u)) (avoid A S) hp hdis,
        prob_not_event, ih]

end StrongFKG
