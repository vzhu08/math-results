import AstraLive.Pivot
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

theorem threshold_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : Set G) (ha : A.Nonempty) (hb : B.Nonempty)
    (U : G → G → Set (Fin n)) (meet : ∀ g a b, a ∈ A → b ∈ B → ∃ i, i ∈ U g a ∧ i ∈ U g b) :
    ∃ p : G → Fin n, (∀ g a, a ∈ A → ∃ i ∈ U g a, i ≤ p g) ∧
      (∀ g b, b ∈ B → ∃ i ∈ U g b, p g ≤ i) ∧
      ∀ g, ∃ a ∈ A, p g ∈ U g a := by
  classical
  have h := fun g : G => pivot_full A B ha hb (U g)
    (fun a ha' b hb' => meet g a b ha' hb')
  refine ⟨fun g => Classical.choose (h g), ?_, ?_, ?_⟩
  · intro g a ha'
    exact (Classical.choose_spec (h g)).2.1 a ha'
  · intro g b hb'
    exact (Classical.choose_spec (h g)).2.2 b hb'
  · intro g
    exact (Classical.choose_spec (h g)).1

end SupPeriods
