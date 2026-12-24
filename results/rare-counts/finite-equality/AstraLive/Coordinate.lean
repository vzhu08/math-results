import AstraLive.Transitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace StrongFKG

def removeAt {α : Type*} : ℕ → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | j+1, x :: xs => x :: removeAt j xs

def atDefault {α : Type*} (d : α) : ℕ → List α → α
  | _, [] => d
  | 0, x :: _ => x
  | j+1, _ :: xs => atDefault d j xs

def insertAt {α : Type*} : ℕ → α → List α → List α
  | 0, a, xs => a :: xs
  | _+1, a, [] => [a]
  | j+1, a, x :: xs => x :: insertAt j a xs

theorem coordinate_expectation (ps : List ℝ) (j : ℕ) (hj : j < ps.length)
    (f : List Bool → ℝ) :
    expect ps f =
      (1-atDefault 0 j ps)*expect (removeAt j ps) (fun u => f (insertAt j false u)) +
      atDefault 0 j ps*expect (removeAt j ps) (fun u => f (insertAt j true u)) := by
  induction ps generalizing j f with
  | nil => simp at hj
  | cons p ps ih =>
      cases j with
      | zero => rfl
      | succ j =>
          have hj' : j < ps.length := Nat.lt_of_succ_lt_succ hj
          simp only [expect, atDefault, removeAt, insertAt]
          rw [ih j hj' (fun u => f (false :: u)),
              ih j hj' (fun u => f (true :: u))]
          ring

theorem coordinate_bias_data (ps : List ℝ) (j : ℕ) (hj : j < ps.length)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) :
    (0 < atDefault 0 j ps ∧ atDefault 0 j ps < 1) ∧
      (∀ p ∈ removeAt j ps, 0 < p ∧ p < 1) ∧
      (removeAt j ps).length+1 = ps.length := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
      have hp₀ : 0 < p ∧ p < 1 := hp p (by simp)
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      cases j with
      | zero =>
          exact ⟨hp₀, hps, rfl⟩
      | succ j =>
          have hj' : j < ps.length := Nat.lt_of_succ_lt_succ hj
          obtain ⟨ha, hb, hl⟩ := ih j hj' hps
          simp only [atDefault, removeAt, List.length_cons]
          refine ⟨ha, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hp₀
            · exact hb q hq
          · exact congrArg Nat.succ hl

theorem insert_ordered (j : ℕ) (a b : Bool) (u v : List Bool)
    (hab : a ≤ b) (huv : List.Forall₂ (· ≤ ·) u v) :
    List.Forall₂ (· ≤ ·) (insertAt j a u) (insertAt j b v) := by
  induction huv generalizing j with
  | nil =>
      cases j with
      | zero => exact .cons hab .nil
      | succ j => exact .cons hab .nil
  | cons hxy htail ih =>
      cases j with
      | zero => exact .cons hab (.cons hxy htail)
      | succ j => exact .cons hxy (ih j)

private theorem count_cons_add (b : Bool) (v w : List Bool) (m : Nat)
    (h : v.count true = w.count true + m) :
    (b :: v).count true = (b :: w).count true + m := by
  cases b <;> simp [List.count_cons, h, Nat.add_right_comm] <;> omega

theorem coordinate_restore (u : List Bool) (j : ℕ) (hj : j < u.length) :
    insertAt j (atDefault false j u) (removeAt j u) = u ∧
      (removeAt j u).length+1 = u.length ∧
      (∀ i, i ≠ j → atDefault false i (insertAt j false (removeAt j u)) = atDefault false i u) ∧
      (atDefault false j (insertAt j false (removeAt j u)) = false) ∧
      (u.count true = (removeAt j u).count true + (if atDefault false j u then 1 else 0)) := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
      cases j with
      | zero =>
          refine ⟨rfl, rfl, ?_, rfl, ?_⟩
          · intro i hi
            cases i with
            | zero => exact (hi rfl).elim
            | succ i => rfl
          · cases b <;> simp [atDefault, removeAt, List.count_cons]
      | succ j =>
          have hj' : j < u.length := Nat.lt_of_succ_lt_succ hj
          obtain ⟨hr, hl, ho, hf, hc⟩ := ih j hj'
          simp only [atDefault, removeAt, insertAt, List.length_cons]
          refine ⟨?_, ?_, ?_, hf, ?_⟩
          · exact congrArg (List.cons b) hr
          · exact congrArg Nat.succ hl
          · intro i hi
            cases i with
            | zero => rfl
            | succ i =>
                exact ho i (fun h => hi (congrArg Nat.succ h))
          · exact count_cons_add b u (removeAt j u) _ hc

end StrongFKG
