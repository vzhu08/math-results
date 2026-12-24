import AstraLive.Opposite
import AstraLive.Intersection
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

theorem crossmeet_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (L : G → ℝ) (metric : ∀ a b, dist (x a) (x b) = L (a-b))
    (sym : ∀ a, L (-a) = L a) (P : Set G) (C : G → Set G)
    (neg : ∀ a, a ∈ P ↔ -a ∈ P) (cn : ∀ a, C (-a) = C a)
    (edge : ∀ a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P → a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b) :
    let U := fun (u a : G) => {i : Fin n | a ≠ 0 ∧ ∃ b : G, b ≠ 0 ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x (u+a) i - s*x u i = L a ∧ s*x u i - s*x (u+b) i = L b}
    ∀ u a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P →
      (∃ i, i ∈ U u a ∧ i ∈ U u b) ∧ (∃ i, i ∈ U (u+a) (-a) ∧ i ∈ U (u+b) (-b)) := by
  intro U u a b hc hne ha hb
  obtain ⟨ha0, hb0, heq⟩ := edge a b hc hne ha hb
  have hneg : -b ∉ P := fun h => hb ((neg b).mpr h)
  have hadd := (edge a (-b) (hc.trans (cn b).symm) hne ha hneg).2.2
  rw [sub_neg_eq_add, sym b] at hadd
  exact ⟨intersection_full x hx ht L metric sym u a b ha0 hb0 heq,
    opposite_full x hx ht L metric sym u a b ha0 hb0 hadd⟩

end SupPeriods
