import AstraLive.Chooseedge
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

theorem retained_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (A B : Set G) (U : G → G → Set (Fin n)) (p : G → Fin n)
    (na : ∀ a, a ∈ A ↔ -a ∈ A) (nb : ∀ a, a ∈ B ↔ -a ∈ B)
    (dis : ∀ g a i, i ∈ U g a → i ∉ U (g+a) (-a))
    (diag : ∀ g a b, a ∈ A → b ∈ B → ∃ i, i ∈ U (g+a) (-a) ∧ i ∈ U (g+b) (-b))
    (pa : ∀ g a, a ∈ A → ∃ i ∈ U g a, i ≤ p g)
    (pb : ∀ g b, b ∈ B → ∃ i ∈ U g b, p g ≤ i)  :
    let left := fun g a => a ∈ A ∧ ∀ i ∈ U g a, p g ≤ i
    let right := fun g b => b ∈ B ∧ ∀ i ∈ U g b, i ≤ p g
    let E := fun (R : G → G → Prop) g h => R g (h-g) ∧ R h (g-h)
    ∃ c : G → Bool, (∀ g h, E left g h → c g = true ∨ c h = true) ∧
      (∀ g h, E right g h → c g = false ∨ c h = false) := by
  intro left right E
  have shift : ∀ g h : G, g + (h - g) = h := by
    intro g h
    rw [add_comm, sub_add_cancel]
  refine chooseedge_full (E left) (E right) ?_ ?_ p ?_ ?_ ?_
  · intro g h e
    exact ⟨e.2, e.1⟩
  · intro g h e
    exact ⟨e.2, e.1⟩
  · intro g h e heq
    obtain ⟨i, hi, hip⟩ := pa g (h - g) e.1.1
    obtain ⟨j, hj, hjp⟩ := pa h (g - h) e.2.1
    have hi' : i = p g := le_antisymm hip (e.1.2 i hi)
    have hj' : j = p h := le_antisymm hjp (e.2.2 j hj)
    have hd := dis g (h - g) i hi
    rw [shift, neg_sub] at hd
    apply hd
    rw [hi', heq, ← hj']
    exact hj
  · intro g h e heq
    obtain ⟨i, hi, hip⟩ := pb g (h - g) e.1.1
    obtain ⟨j, hj, hjp⟩ := pb h (g - h) e.2.1
    have hi' : i = p g := le_antisymm (e.1.2 i hi) hip
    have hj' : j = p h := le_antisymm (e.2.2 j hj) hjp
    have hd := dis g (h - g) i hi
    rw [shift, neg_sub] at hd
    apply hd
    rw [hi', heq, ← hj']
    exact hj
  · intro g h k ea eb
    obtain ⟨i, hi, hj⟩ := diag g (h - g) (k - g) ea.1.1 eb.1.1
    simp only [shift, neg_sub] at hi hj
    exact le_trans (ea.2.2 i hi) (eb.2.2 i hj)

end SupPeriods
