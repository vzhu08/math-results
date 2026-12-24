import AstraLive.Crossing
import AstraLive.Maximal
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

theorem separate_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (sides : ∀ P : Set G, (0:G) ∉ P → P.Nonempty →
      (∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b) →
      (∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) →
      (∀ a, a ∈ P ↔ -a ∈ P) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P)) :
    let E := fun a b => a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b
    (∀ a b, E a b → E (-a) b) ∧ (∀ a b c d, E a b → E b c → E c d → E a d) := by
  refine crossing_full L h0 hp symm sub ?_
  intro d e hd he hde
  have hn : (0 : G) ∉ ({d, e} : Set G) := by
    simp [Ne.symm hd, Ne.symm he]
  have hi : ∀ a ∈ ({d, e} : Set G), ∀ b ∈ ({d, e} : Set G),
      L (a - b) < L a + L b := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · rw [sub_self, h0]
      exact add_pos (hp d hd) (hp d hd)
    · exact hde
    · rw [← symm (e - d), neg_sub, add_comm (L e) (L d)]
      exact hde
    · rw [sub_self, h0]
      exact add_pos (hp e he) (hp e he)
  obtain ⟨P, hP, hz, hind, hmax⟩ :=
    maximal_full L h0 hp symm sub {d, e} hn hi
  have hdP : d ∈ P := hP (by simp)
  have heP : e ∈ P := hP (by simp)
  exact ⟨P, hdP, heP, sides P hz ⟨d, hdP⟩ hind hmax⟩

end SupPeriods
