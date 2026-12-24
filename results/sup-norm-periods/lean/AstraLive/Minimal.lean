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

theorem minimal_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) :
    let R := fun y : G → Fin n → ℝ => Function.Injective y ∧
      ∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)
    let W := fun y : G → Fin n → ℝ => {q : G × G × Fin n |
      q.1 ≠ q.2.1 ∧ y q.1 q.2.2 - y q.2.1 q.2.2 = dist (y q.1) (y q.2.1)}
    ∃ y, R y ∧ W y ⊆ W x ∧ ∀ z, R z → W z ⊆ W y → W z = W y := by
  classical
  intro R W
  let S := {s : Set (G × G × Fin n) | ∃ y, R y ∧ W y ⊆ W x ∧ W y = s}
  have hS : S.Nonempty := ⟨W x, x, ⟨hx, ht⟩, Set.Subset.rfl, rfl⟩
  obtain ⟨s, hs, hmin⟩ := (Set.toFinite S).exists_minimal hS
  obtain ⟨y, hy, hyx, rfl⟩ := hs
  refine ⟨y, hy, hyx, ?_⟩
  intro z hz hzy
  exact Set.Subset.antisymm hzy (hmin ⟨z, hz, hzy.trans hyx, rfl⟩ hzy)

end SupPeriods
