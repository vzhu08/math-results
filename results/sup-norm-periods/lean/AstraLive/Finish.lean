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

theorem finish_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (U : G → G → Set (Fin n)) (P : Set G) (C : G → Set G)
    (H : Set G → G → Fin n → Bool) (s : G → Fin n → Bool)
    (wins : ∀ u a, a ≠ 0 → ∃ i,
      |x (u+a) i - x u i| = dist (x (u+a)) (x u) ∧
      (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) ∧
      (i ∈ U (u+a) (-a) → (H (C (-a)) (u+a) i = true ↔ -a ∈ P)))
    (rule : ∀ u a i, a ≠ 0 → (i ∈ U u a → (H (C a) u i = true ↔ a ∈ P)) →
      (x u i - x (u+a) i = dist (x u) (x (u+a)) → s u i = true) ∧
      (x (u+a) i - x u i = dist (x u) (x (u+a)) → s u i = false)) :
    ∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false) := by
  intro u v huv
  let a := v - u
  have ha : a ≠ 0 := sub_ne_zero.mpr huv.symm
  have hf : u + a = v := by
    change u + (v - u) = v
    rw [add_comm, sub_add_cancel]
  have hb : u + a + (-a) = u := by
    rw [add_assoc, add_neg_cancel, add_zero]
  obtain ⟨i, hi, hu, hv⟩ := wins u a ha
  have h₁ := rule u a i ha hu
  have h₂ := rule (u + a) (-a) i (neg_ne_zero.mpr ha) hv
  rw [hb, hf, dist_comm (x v) (x u)] at h₂
  rw [hf] at h₁
  rw [hf, dist_comm (x v) (x u)] at hi
  refine ⟨i, ?_⟩
  rcases le_total (x u i) (x v i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    exact Or.inr ⟨hi, h₂.1 hi, h₁.2 hi⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hi
    exact Or.inl ⟨hi, h₁.1 hi, h₂.2 hi⟩

end SupPeriods
