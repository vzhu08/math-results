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

theorem size_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) [Fintype X] (s : X → Fin n → Bool)
    (signs : ∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false))  :
    Fintype.card X ≤ 2^n := by
  have hs : Function.Injective s := by
    intro u v huv
    by_contra hne
    obtain ⟨i, hi⟩ := signs u v hne
    have heq := congrFun huv i
    rcases hi with ⟨_, hu, hv⟩ | ⟨_, hv, hu⟩
    · simp [hu, hv] at heq
    · simp [hu, hv] at heq
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective s hs

end SupPeriods
