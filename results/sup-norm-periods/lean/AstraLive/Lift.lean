import AstraLive.Transfer
import AstraLive.Stable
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

theorem lift_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (solve : ∀ z : G → Fin n → ℝ, Function.Injective z →
      (∀ a b t : G, dist (z (a+t)) (z (b+t)) = dist (z a) (z b)) →
      ∀ ρ : ℝ, 0 < ρ → (∀ y : G → Fin n → ℝ,
        (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
        (∀ a, dist (y a) (z a) < ρ) → ∀ a b, a ≠ b → ∀ i,
        z a i - z b i = dist (z a) (z b) → y a i - y b i = dist (y a) (y b)) →
      (∃ s : G → Fin n → Bool, ∀ u v, u ≠ v → ∃ i, (z u i - z v i = dist (z u) (z v) ∧ s u i = true ∧ s v i = false) ∨
      (z v i - z u i = dist (z u) (z v) ∧ s v i = true ∧ s u i = false))) :
    ∃ s : G → Fin n → Bool, ∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false) := by
  obtain ⟨z, hz, hzx, δ, hδ, hstable⟩ := stable_full x hx ht
  have hforward : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (z a) < δ) → ∀ a b, a ≠ b → ∀ i,
      z a i - z b i = dist (z a) (z b) → y a i - y b i = dist (y a) (y b) := by
    intro y hyt hy a b hab i hi
    have he := (hstable y hyt hy).2
    exact ((Set.ext_iff.mp he (a, b, i)).mpr ⟨hab, hi⟩).2
  obtain ⟨s, hs⟩ := solve z hz.1 hz.2 δ hδ hforward
  refine ⟨s, transfer_full z x ?_ s hs⟩
  intro a b hab i hi
  exact (@hzx (a, b, i) ⟨hab, hi⟩).2

end SupPeriods
