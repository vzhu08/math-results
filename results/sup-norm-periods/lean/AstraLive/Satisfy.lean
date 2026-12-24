import AstraLive.Win
import AstraLive.Unmixed
import AstraLive.Ordinary
import AstraLive.Finish
import AstraLive.Requests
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

theorem satisfy_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (P : Set G) (C : G → Set G)
    (side : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P))
    (same : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a = C b)
    (nonempty : ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → C a ≠ ∅) (H : Set G → G → Fin n → Bool) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)  :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    (∀ g a b, C a ≠ ∅ → C a = C b → (a ∈ P ↔ b ∉ P) →
      (∃ i ∈ U g a, (H (C a) g i = true ↔ a ∈ P)) ∨
      (∃ i ∈ U (g+a) (-a), (H (C (-a)) (g+a) i = true ↔ -a ∈ P))) →
    ∃ s : G → Fin n → Bool, ∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false) := by
  intro U sel
  obtain ⟨s, hs⟩ := requests_full x hx ht L metric sym P C side same nonempty H
  refine ⟨s, finish_full x hx ht U P C H s ?_ hs⟩
  intro u a ha
  by_cases h : ∃ b, b ≠ 0 ∧ L (a-b) = L a + L b
  · exact win_full x hx ht L metric sym P C side same nonempty H short sel u a ha h
  · obtain ⟨i, hi⟩ := ordinary_full x hx ht u a ha
    obtain ⟨h₁, h₂⟩ := unmixed_full x hx ht L metric sym u a ha h i
    exact ⟨i, hi, fun hj => False.elim (h₁ hj), fun hj => False.elim (h₂ hj)⟩

end SupPeriods
