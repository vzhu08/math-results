import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped Classical
noncomputable section
namespace RwgMst

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Sample (n K : ℕ) := Edge n → Fin (K + 1)
variable {n K : ℕ}

def mass (p : ℝ) (w : Sample n K) : ℝ :=
  ∏ e, if (w e).val = 0 then 1 - p else p / (K : ℝ)

def spans (S : Finset (Edge n)) : Prop :=
  ∀ D : Finset (Fin n), D.Nonempty → D ≠ univ →
    ∃ e ∈ S, (e.val.1 ∈ D ∧ e.val.2 ∉ D) ∨ (e.val.2 ∈ D ∧ e.val.1 ∉ D)

def present (w : Sample n K) : Finset (Edge n) := univ.filter (fun e => (w e).val ≠ 0)

def seen (w : Sample n K) (t : ℕ) : Finset (Edge n) :=
  univ.filter (fun e => (w e).val ≠ 0 ∧ (w e).val ≤ t)

theorem seen_final (w : Sample n K) : seen w K = present w := by
  ext e
  simp [seen, present, Nat.le_of_lt_succ (w e).isLt]

def treeCost (w : Sample n K) : ℕ :=
  sInf {r : ℕ | ∃ S : Finset (Edge n), S ⊆ present w ∧
    S.card = n - 1 ∧ spans S ∧ r = ∑ e ∈ S, (w e).val}

def isClosed (S : Finset (Edge n)) (A : Finset (Fin n)) : Prop :=
  ∀ e ∈ S, (e.val.1 ∈ A ↔ e.val.2 ∈ A)

def isBlock (S : Finset (Edge n)) (A : Finset (Fin n)) : Prop :=
  A.Nonempty ∧ isClosed S A ∧ ∀ B ⊆ A, B.Nonempty → isClosed S B → B = A

def blocks (S : Finset (Edge n)) : Finset (Finset (Fin n)) :=
  univ.filter (isBlock S)

@[simp] theorem mem_blocks {A : Finset (Fin n)} {S : Finset (Edge n)} :
    A ∈ blocks S ↔ isBlock S A := by simp [blocks]

def edgeIn (A : Finset (Fin n)) (e : Edge A.card) : Edge n :=
  ⟨(A.orderEmbOfFin rfl e.val.1, A.orderEmbOfFin rfl e.val.2),
    (A.orderEmbOfFin rfl).strictMono e.property⟩

def induce (w : Sample n K) (A : Finset (Fin n)) : Sample A.card K :=
  fun e => w (edgeIn A e)

def tail (p : ℝ) (K t : ℕ) := 1 - p * (t : ℝ) / K

end RwgMst
