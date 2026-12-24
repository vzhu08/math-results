import AstraLive.Meet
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

theorem ordinary_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (u a : G) (ha : a ≠ 0) :
    ∃ i : Fin n, |x (u+a) i - x u i| = dist (x (u+a)) (x u) := by
  have hne : u + a ≠ u := by
    simpa using ha
  obtain ⟨i, s, hs, h, _⟩ := meet_full x hx ht u (u + a) u hne (by simp)
  refine ⟨i, ?_⟩
  have hd : 0 ≤ dist (x (u + a)) (x u) := dist_nonneg
  rcases hs with rfl | rfl
  · simp only [one_mul] at h
    rw [h, abs_of_nonneg hd]
  · have he : x (u + a) i - x u i = -dist (x (u + a)) (x u) := by
      linarith only [h]
    rw [he, abs_neg, abs_of_nonneg hd]

end SupPeriods
