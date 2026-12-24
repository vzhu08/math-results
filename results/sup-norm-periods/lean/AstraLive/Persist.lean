import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SupPeriods

theorem persist_full {G : Type} {n : ℕ} (x y : G → Fin n → ℝ)
    (hi : Function.Injective x) (keep : ∀ a b, a ≠ b → ∀ i, x a i - x b i = dist (x a) (x b) →
      y a i - y b i = dist (y a) (y b))
    (a b c : G) (h : dist (x a) (x c) = dist (x a) (x b) + dist (x b) (x c)) :
    dist (y a) (y c) = dist (y a) (y b) + dist (y b) (y c) := by
  by_cases hab : a = b
  · subst b
    simp
  by_cases hbc : b = c
  · subst c
    simp
  have hp : 0 < dist (x a) (x c) := by
    rw [h]
    exact add_pos (dist_pos.mpr (hi.ne hab)) (dist_pos.mpr (hi.ne hbc))
  have hw : ∃ i, dist (x a i) (x c i) = dist (x a) (x c) := by
    by_contra! hn
    have ht : dist (x a) (x c) < dist (x a) (x c) := by
      apply (dist_pi_lt_iff hp).2
      intro i
      exact lt_of_le_of_ne (dist_le_pi_dist (x a) (x c) i) (hn i)
    exact (lt_irrefl _ ht)
  obtain ⟨i, hiw⟩ := hw
  have bound (f : G → Fin n → ℝ) (u v : G) :
      f u i - f v i ≤ dist (f u) (f v) := by
    have ht := dist_le_pi_dist (f u) (f v) i
    rw [Real.dist_eq] at ht
    exact le_trans (le_abs_self _) ht
  have aux (u v w : G) (huv : u ≠ v) (hvw : v ≠ w)
      (he : x u i - x w i = dist (x u) (x v) + dist (x v) (x w)) :
      dist (y u) (y w) = dist (y u) (y v) + dist (y v) (y w) := by
    have h₁ : x u i - x v i = dist (x u) (x v) := by
      linarith [bound x u v, bound x v w]
    have h₂ : x v i - x w i = dist (x v) (x w) := by
      linarith [bound x u v, bound x v w]
    apply le_antisymm (dist_triangle _ _ _)
    linarith [keep u v huv i h₁, keep v w hvw i h₂, bound y u w]
  rw [Real.dist_eq, h] at hiw
  rcases le_total (x c i) (x a i) with hs | hs
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hiw
    exact aux a b c hab hbc hiw
  · rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hiw
    have he : x c i - x a i = dist (x c) (x b) + dist (x b) (x a) := by
      rw [dist_comm (x c) (x b), dist_comm (x b) (x a)]
      linarith
    have ht := aux c b a (Ne.symm hbc) (Ne.symm hab) he
    rw [dist_comm (y c) (y a), dist_comm (y c) (y b),
      dist_comm (y b) (y a), add_comm] at ht
    exact ht

end SupPeriods
