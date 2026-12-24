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

theorem independent_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) [DecidableEq G] (P : Set G) [DecidablePred (fun u => u ∈ P)]
    (zero : (0:G) ∉ P) (nonempty : P.Nonempty)
    (indep : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) :
    let s := fun u : G => if u ∈ P then (-1:ℝ) else 1
    (∀ u, |s u| ≤ 1) ∧ (∀ u v, L (u-v) = L u + L v → 0 ≤ s u + s v) ∧
      (∀ u, ∃ v, L (u-v) = L u + L v ∧ s u + s v = 0) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ P <;> simp [s, hu]
  · intro u v huv
    by_cases hu : u ∈ P
    · have hv : v ∉ P := fun hv => (ne_of_lt (indep u hu v hv)) huv
      norm_num [s, hu, hv]
    · by_cases hv : v ∈ P <;> norm_num [s, hu, hv]
  · intro u
    by_cases hu : u ∈ P
    · exact ⟨0, by simp [h0], by simp [s, hu, zero]⟩
    by_cases hz : u = 0
    · subst u
      obtain ⟨v, hv⟩ := nonempty
      exact ⟨v, by simp [h0, symm], by simp [s, zero, hv]⟩
    obtain ⟨v, hv, he⟩ := maximal u hz hu
    exact ⟨v, he, by simp [s, hu, hv]⟩

end SupPeriods
