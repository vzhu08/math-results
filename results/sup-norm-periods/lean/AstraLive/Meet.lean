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

theorem meet_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (u v w : G) (hne : v ≠ w)
    (add : dist (x v) (x w) = dist (x v) (x u) + dist (x u) (x w)) :
    ∃ i : Fin n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      s*x v i - s*x u i = dist (x v) (x u) ∧
      s*x u i - s*x w i = dist (x u) (x w) := by
  have hp : 0 < dist (x v) (x w) := dist_pos.mpr (hx.ne hne)
  have h : ¬ ∀ i : Fin n, dist (x v i) (x w i) < dist (x v) (x w) := by
    intro hall
    exact (lt_irrefl _) ((dist_pi_lt_iff hp).mpr hall)
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hfull := le_of_not_gt hi
  rw [Real.dist_eq] at hfull
  have bound (a b : G) : |x a i - x b i| ≤ dist (x a) (x b) := by
    rw [← Real.dist_eq]
    apply le_of_not_gt
    intro hlt
    have hpos : 0 < dist (x a i) (x b i) := lt_of_le_of_lt dist_nonneg hlt
    exact (lt_irrefl _) ((dist_pi_lt_iff hpos).mp hlt i)
  have h₁ := abs_le.mp (bound v u)
  have h₂ := abs_le.mp (bound u w)
  rcases le_total (x w i) (x v i) with hwv | hvw
  · rw [abs_of_nonneg (sub_nonneg.mpr hwv)] at hfull
    refine ⟨i, 1, Or.inl rfl, ?_, ?_⟩ <;>
      linarith only [h₁.2, h₂.2, add, hfull]
  · rw [abs_of_nonpos (sub_nonpos.mpr hvw)] at hfull
    refine ⟨i, -1, Or.inr rfl, ?_, ?_⟩ <;>
      linarith only [h₁.1, h₂.1, add, hfull]

end SupPeriods
