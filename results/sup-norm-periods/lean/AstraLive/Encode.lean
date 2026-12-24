import AstraLive.Component
import AstraLive.Maximal
import AstraLive.Separate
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

theorem encode_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) [Nontrivial G] (sides : ∀ P : Set G, (0:G) ∉ P → P.Nonempty →
      (∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b) →
      (∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) →
      (∀ a, a ∈ P ↔ -a ∈ P) ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P))  :
    let E := fun a b => a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b
    ∃ (P : Set G) (C : G → Set G), (∀ a, a ∈ P ↔ -a ∈ P) ∧
      (∀ a b, E a b → (a ∈ P ↔ b ∉ P)) ∧
      (∀ a, C (-a) = C a) ∧ (∀ a b, E a b → C a = C b) ∧ (∀ a b, E a b → C a ≠ ∅) ∧
      ∀ a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P → E a b := by
  intro E
  obtain ⟨hneg, hpath⟩ := separate_full L h0 hp symm sub sides
  obtain ⟨d, hd⟩ := exists_ne (0 : G)
  have hn : (0 : G) ∉ ({d} : Set G) := by
    simp [Ne.symm hd]
  have hi : ∀ a ∈ ({d} : Set G), ∀ b ∈ ({d} : Set G),
      L (a - b) < L a + L b := by
    intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb
    rw [ha, hb, sub_self, h0]
    exact add_pos (hp d hd) (hp d hd)
  obtain ⟨P, hP, hz, hind, hmax⟩ :=
    maximal_full L h0 hp symm sub {d} hn hi
  have hne : P.Nonempty := ⟨d, hP (by simp)⟩
  obtain ⟨hs, he⟩ := sides P hz hne hind hmax
  have hside : ∀ a b, E a b → (a ∈ P ↔ b ∉ P) := by
    intro a b hab
    exact he a b hab.1 hab.2.1 hab.2.2
  have hsym : ∀ a b, E a b → E b a := by
    intro a b hab
    refine ⟨hab.2.1, hab.1, ?_⟩
    rw [← symm (b - a), neg_sub, add_comm (L b) (L a)]
    exact hab.2.2
  obtain ⟨C, hC⟩ := component_full E hsym hneg hpath P hside
  exact ⟨P, C, hs, hside, hC⟩

end SupPeriods
