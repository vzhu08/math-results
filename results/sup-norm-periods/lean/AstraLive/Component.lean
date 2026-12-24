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

theorem component_full {G : Type} [AddCommGroup G] [Fintype G] (E : G → G → Prop) (sym : ∀ a b, E a b → E b a)
    (neg : ∀ a b, E a b → E (-a) b)
    (path : ∀ a b c d, E a b → E b c → E c d → E a d)
    (P : Set G) (side : ∀ a b, E a b → (a ∈ P ↔ b ∉ P)) :
    ∃ C : G → Set G, (∀ a, C (-a) = C a) ∧ (∀ a b, E a b → C a = C b) ∧ (∀ a b, E a b → C a ≠ ∅) ∧
      ∀ a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P → E a b := by
  let C : G → Set G := fun a => {x | E a x ∨ ∃ y, E a y ∧ E y x}
  have hn : ∀ a x, E (-a) x ↔ E a x := by
    intro a x
    constructor
    · intro h
      simpa only [neg_neg] using neg (-a) x h
    · exact neg a x
  have hstep : ∀ a b, E a b → C a ⊆ C b := by
    intro a b hab x hx
    rcases hx with hax | ⟨y, hay, hyx⟩
    · exact Or.inr ⟨a, sym a b hab, hax⟩
    · exact Or.inl (path b a y x (sym a b hab) hay hyx)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro a
    apply Set.ext
    intro x
    change (E (-a) x ∨ ∃ y, E (-a) y ∧ E y x) ↔
      (E a x ∨ ∃ y, E a y ∧ E y x)
    simp only [hn]
  · intro a b hab
    exact Set.Subset.antisymm (hstep a b hab) (hstep b a (sym a b hab))
  · intro a b hab
    apply Set.nonempty_iff_ne_empty.mp
    exact ⟨b, Or.inl hab⟩
  · intro a b heq hne ha hb
    rw [heq] at hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbb : b ∈ C b := by
      rcases hx with hbx | ⟨y, hby, _⟩
      · exact Or.inr ⟨x, hbx, sym b x hbx⟩
      · exact Or.inr ⟨y, hby, sym b y hby⟩
    rw [← heq] at hbb
    rcases hbb with hab | ⟨y, hay, hyb⟩
    · exact hab
    · exact ((side a y hay).mp ha ((side y b hyb).mpr hb)).elim

end SupPeriods
