import AstraLive.YoungRuns1a.Runs
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace YoungRuns1a

noncomputable section
open scoped Classical
variable {R : Type*} [Ring R] (S : Fin 3 → R)

/-- Ordered product of the step operators, zero for a forbidden word. -/
def wordWeight (l : List (Fin 3)) : R :=
  if Legal l then (l.map S).prod else 0

def paths (m : ℕ) : R :=
  ∑ w : Fin m → Fin 3, wordWeight S (List.ofFn w)

def starts (i : Fin 3) (m : ℕ) : R :=
  ∑ w : Fin m → Fin 3, if (List.ofFn w).head? = some i then wordWeight S (List.ofFn w) else 0

private theorem sum_first (m : ℕ) (f : List (Fin 3) → R) :
    (∑ w : Fin (m+1) → Fin 3, f (List.ofFn w)) =
      ∑ i : Fin 3, ∑ w : Fin m → Fin 3, f (i :: List.ofFn w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)).sum_comp
    (fun w => f (List.ofFn w)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, List.ofFn_cons]

@[simp] theorem paths_zero : paths S 0 = 1 := by
  simp [paths, wordWeight]

@[simp] theorem starts_zero (i : Fin 3) : starts S i 0 = 0 := by
  simp [starts]

theorem starts_succ (i : Fin 3) (m : ℕ) :
    starts S i (m+1) = ∑ w : Fin m → Fin 3, wordWeight S (i :: List.ofFn w) := by
  unfold starts
  rw [sum_first m (fun l => if l.head? = some i then wordWeight S l else 0)]
  simp only [List.head?_cons, Option.some.injEq, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact Fintype.sum_ite_eq' _ _

@[simp] theorem starts_one (i : Fin 3) : starts S i 1 = 0 := by
  rw [starts_succ]
  simp [wordWeight]

theorem paths_succ (m : ℕ) : paths S (m+1) = ∑ i, starts S i (m+1) := by
  simp only [starts_succ, paths, sum_first]

private theorem pair_weight (i : Fin 3) (l : List (Fin 3)) :
    wordWeight S (i :: i :: l) =
      S i * wordWeight S (i :: l) + S i * S i *
        (wordWeight S l - if l.head? = some i then wordWeight S l else 0) := by
  by_cases h : l.head? = some i
  · simp [wordWeight, legal_pair, h, mul_ite]
  · have hi : ¬ Legal (i :: l) := by
      cases l with
      | nil => exact illegal_single _
      | cons j l =>
        simp only [List.head?_cons, Option.some.injEq] at h
        simp [legal_pair, h]
    simp [wordWeight, legal_pair, h, hi, mul_ite, mul_assoc]

/-- A run starting in direction i either extends an existing run by one step
or has length two followed by a word not starting in direction i. -/
theorem starts_step (i : Fin 3) (m : ℕ) :
    starts S i (m+2) = S i * starts S i (m+1) +
      S i * S i * (paths S m - starts S i m) := by
  rw [starts_succ, sum_first m (fun l => wordWeight S (i :: l))]
  rw [Fintype.sum_eq_single i]
  · rw [starts_succ]
    simp only [paths, starts, pair_weight, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  · intro j h
    simp [wordWeight, legal_pair, h]

/-- The recurrence fixes every coefficient, even for noncommuting steps. -/
theorem graded_unique (U : ℕ → R) (A : Fin 3 → ℕ → R) (hU : U 0 = 1)
    (hA : ∀ i, A i 0 = 0) (h₁ : ∀ i, A i 1 = 0)
    (hs : ∀ m, U (m+1) = ∑ i, A i (m+1))
    (hr : ∀ i m, A i (m+2) = S i * A i (m+1) + S i * S i * (U m - A i m)) :
    ∀ m, U m = paths S m ∧ ∀ i, A i m = starts S i m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [hU, hA]
    | succ n =>
      have he (i : Fin 3) : A i (n+1) = starts S i (n+1) := by
        cases n with
        | zero => simp [h₁]
        | succ k =>
          rw [hr, starts_step, (ih (k+1) (by omega)).2 i, (ih k (by omega)).1,
            (ih k (by omega)).2 i]
      exact ⟨by rw [hs, paths_succ]; exact Finset.sum_congr rfl (fun i _ => he i), he⟩

end
end YoungRuns1a
