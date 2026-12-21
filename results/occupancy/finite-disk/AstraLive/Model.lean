import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

noncomputable section
open Finset
namespace Vacancy

structure Row (α Ω : Type*) [Fintype Ω] (B : ℕ) where
  p : Ω → ℝ
  hit : Ω → Finset α
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a ≤ 1
  small : ∀ a, (hit a).card ≤ B

variable {α Ω : Type*} [DecidableEq α] [Fintype Ω] {B : ℕ}

def Row.ban (i : α) (r : Row α Ω B) : Row α Ω B where
  p a := if i ∈ r.hit a then 0 else r.p a
  hit := r.hit
  nonneg a := by split <;> [exact le_rfl; exact r.nonneg a]
  total := by
    refine le_trans (sum_le_sum ?_) r.total
    intro a _
    split <;> [exact r.nonneg a; exact le_rfl]
  small := r.small

def Row.hitProb (r : Row α Ω B) (i : α) : ℝ :=
  ∑ a ∈ univ.filter (fun a => i ∈ r.hit a), r.p a

def Z (w : α → ℂ) : List (Row α Ω B) → Finset α → ℂ
  | [], J => ∏ j ∈ J, (1 + w j)
  | r :: rs, J => ∑ a, (r.p a : ℂ) * Z w rs (J \ r.hit a)

def bound (i : α) (rs : List (Row α Ω B)) : ℝ :=
  (rs.map fun r => 1 - r.hitProb i / 2).prod

end Vacancy
