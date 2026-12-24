import AstraLive.Strictify
import AstraLive.Stretch
import AstraLive.Size
import AstraLive.Signs
import AstraLive.Install
import AstraLive.Regular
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

theorem action_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) (hx : Function.Injective x) {G : Type} [AddCommGroup G]
    (T : G → X → X) (zero : ∀ u, T 0 u = u)
    (act : ∀ g h u, T (g+h) u = T g (T h u))
    (trans : ∀ u v, ∃ g, T g u = v)
    (iso : ∀ g u v, dist (x (T g u)) (x (T g v)) = dist (x u) (x v)) [Fintype X] :
    Fintype.card X ≤ 2^n ∧
    ∃ s : X → Fin n → Bool,
      (∀ u v, u ≠ v → ∃ i, (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
        (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false)) ∧
      ∀ ε : ℝ, 0 < ε →
      let y := fun (u : X) (i : Fin n) => x u i + ε * (if s u i then (1:ℝ) else -1)
      Function.Injective y ∧
      (∀ u v, u ≠ v → dist (y u) (y v) = dist (x u) (x v) + 2*ε) ∧
      (∀ g u v, dist (y (T g u)) (y (T g v)) = dist (y u) (y v)) ∧
      ∀ a b c, a ≠ b → b ≠ c → a ≠ c → dist (y a) (y c) < dist (y a) (y b) + dist (y b) (y c) := by
  have hsigns : ∃ s : X → Fin n → Bool, ∀ u v, u ≠ v → ∃ i,
      (x u i - x v i = dist (x u) (x v) ∧ s u i = true ∧ s v i = false) ∨
      (x v i - x u i = dist (x u) (x v) ∧ s v i = true ∧ s u i = false) := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨fun _ _ => false, fun u => (hX.false u).elim⟩
    · letI : Nonempty X := hX
      obtain ⟨op, e, inv, hassoc, hleft, hright, hinv, hcomm, hiso⟩ :=
        regular_full x hx T zero act trans iso
      obtain ⟨inst, ht⟩ :=
        install_full x op e inv hassoc hleft hright hinv hcomm hiso
      letI : AddCommGroup X := inst
      exact signs_full x hx ht
  obtain ⟨s, hs⟩ := hsigns
  refine ⟨size_full x s hs, s, hs, ?_⟩
  intro ε hε y
  have hstretch := stretch_full x s hs ε hε
  obtain ⟨hi, hiso, hstrict⟩ :=
    strictify_full x hx T zero act trans iso y ε hε hstretch
  exact ⟨hi, hstretch, hiso, hstrict⟩

end SupPeriods
