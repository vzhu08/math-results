import AstraLive.Geometry
import AstraLive.Lift
import AstraLive.Decisions
import AstraLive.Satisfy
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

theorem signs_full {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (z : G → Fin n → ℝ) (hi : Function.Injective z)
    (hinv : ∀ g h t : G, dist (z (g+t)) (z (h+t)) = dist (z g) (z h)) :
    ∃ s : G → Fin n → Bool, ∀ g h : G, g ≠ h → ∃ i : Fin n,
      (z g i - z h i = dist (z g) (z h) ∧ s g i = true ∧ s h i = false) ∨
      (z h i - z g i = dist (z g) (z h) ∧ s h i = true ∧ s g i = false) := by
  apply lift_full z hi hinv
  intro x hx ht ρ hr stable
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨fun _ _ => false, ?_⟩
    intro g h hne
    exact (hne (Subsingleton.elim g h)).elim
  · let L : G → ℝ := fun a => dist (x a) (x 0)
    obtain ⟨_, _, hsym, hmetric, _, _⟩ := metric_full x hx ht
    obtain ⟨hshort, P, C, hneg, hside, hcn, hsame, hne, hedge⟩ :=
      geometry_full x hx ht ρ hr stable
    obtain ⟨H, hH⟩ :=
      decisions_full x hx ht L hmetric hsym hshort P C hneg hcn hedge
    exact satisfy_full x hx ht L hmetric hsym P C
      (fun a b ha hb he => hside a b ⟨ha, hb, he⟩)
      (fun a b ha hb he => hsame a b ⟨ha, hb, he⟩)
      (fun a b ha hb he => hne a b ⟨ha, hb, he⟩)
      H hshort hH

end SupPeriods
