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

theorem crossing_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (sep : ∀ d e, d ≠ 0 → e ≠ 0 → L (d-e) < L d + L e →
      ∃ P : Set G, d ∈ P ∧ e ∈ P ∧ (∀ a, a ∈ P ↔ -a ∈ P) ∧
      ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P)) :
    let E := fun a b => a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b
    (∀ a b, E a b → E (-a) b) ∧ (∀ a b c d, E a b → E b c → E c d → E a d) := by
  intro E
  have hle : ∀ x y, L (x - y) ≤ L x + L y := by
    intro x y
    simpa only [sub_eq_add_neg, symm] using sub x (-y)
  constructor
  · intro a b hab
    refine ⟨neg_ne_zero.mpr hab.1, hab.2.1, ?_⟩
    by_contra h
    obtain ⟨P, ha, hb, hs, he⟩ :=
      sep (-a) b (neg_ne_zero.mpr hab.1) hab.2.1
        (lt_of_le_of_ne (hle (-a) b) h)
    exact ((he a b hab.1 hab.2.1 hab.2.2).mp ((hs a).mpr ha)) hb
  · intro a b c d hab hbc hcd
    refine ⟨hab.1, hcd.2.1, ?_⟩
    by_contra h
    obtain ⟨P, ha, hd, hs, he⟩ :=
      sep a d hab.1 hcd.2.1 (lt_of_le_of_ne (hle a d) h)
    have hnb : b ∉ P := (he a b hab.1 hab.2.1 hab.2.2).mp ha
    have hc : c ∈ P := by
      by_contra hnc
      exact hnb ((he b c hbc.1 hbc.2.1 hbc.2.2).mpr hnc)
    exact ((he c d hcd.1 hcd.2.1 hcd.2.2).mp hc) hd

end SupPeriods
