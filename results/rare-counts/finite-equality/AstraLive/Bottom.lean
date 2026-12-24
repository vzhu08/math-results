import AstraLive.Transitions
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

theorem bottom_origin (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hm : ∀ u v, List.Forall₂ (· ≤ ·) u v → Level.rel (F u) (F v))
    (hd : 0 < labelMass ps F .bottom) :
    F (List.replicate ps.length false) = .bottom := by
  have hex : ∃ u : List Bool, u.length = ps.length ∧ F u = .bottom := by
    by_contra hn
    apply hd.ne'
    unfold labelMass
    apply (expect_nonneg_zero ps
      (fun u => if F u = .bottom then (1 : ℝ) else 0) hp (by
        intro u _
        split
        · exact zero_le_one
        · exact le_rfl)).2.mpr
    intro u hu
    exact if_neg (fun h => hn ⟨u, hu, h⟩)
  obtain ⟨u, hu, hFu⟩ := hex
  have hle : ∀ v : List Bool, List.Forall₂ (· ≤ ·) (List.replicate v.length false) v := by
    intro v
    induction v with
    | nil => exact List.Forall₂.nil
    | cons b v ih =>
        rw [List.length_cons, List.replicate_succ]
        exact List.Forall₂.cons (by cases b <;> decide) ih
  have h := hm (List.replicate ps.length false) u (by rw [← hu]; exact hle u)
  rw [hFu] at h
  cases he : F (List.replicate ps.length false) with
  | bottom => rfl
  | branch i => rw [he] at h; exact False.elim h
  | top => rw [he] at h; exact False.elim h

end StrongFKG
