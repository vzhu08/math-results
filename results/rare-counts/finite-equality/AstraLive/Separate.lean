import AstraLive.Transitions
import AstraLive.Harris
import AstraLive.Coordinate
import AstraLive.Witness
import AstraLive.Support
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

theorem separate_witnesses (k n : ℕ) (F : List Bool → Level k)
    (h : ∀ j, j < n → ∀ (u v : List Bool) (i l : Fin k),
      u.length+1 = n → v.length+1 = n →
      F (insertAt j false u) = .bottom → F (insertAt j true u) = .branch i →
      F (insertAt j false v) = .bottom → F (insertAt j true v) = .branch l → i = l) :
    ∀ i l, i ≠ l → ∀ j, ¬ (influential n (witnessEvent F i) j ∧
      influential n (witnessEvent F l) j) := by
  classical
  rintro i l hil j ⟨hi, hl⟩
  have aux : ∀ a : Fin k, influential n (witnessEvent F a) j →
      j < n ∧ ∃ u : List Bool, u.length + 1 = n ∧
        F (insertAt j false u) = .bottom ∧
        F (insertAt j true u) = .branch a := by
    intro a ha
    obtain ⟨hj, v, hv, ⟨hm, he⟩, ht⟩ :=
      influence_witness n j (fun v => MinimalExit F v ∧ F v = .branch a)
        (witnessEvent F a) (by
          intro u _
          simp [witnessEvent]) ha
    have hj' : j < v.length := by omega
    obtain ⟨hr, hlen, _, _, _⟩ := coordinate_restore v j hj'
    rw [ht] at hr
    refine ⟨hj, removeAt j v, hlen.trans hv, hm.2 j hj' ht, ?_⟩
    rw [hr]
    exact he
  obtain ⟨hj, u, hu, hu₀, hu₁⟩ := aux i hi
  obtain ⟨_, v, hv, hv₀, hv₁⟩ := aux l hl
  exact hil (h j hj u v i l hu hv hu₀ hu₁ hv₀ hv₁)

end StrongFKG
