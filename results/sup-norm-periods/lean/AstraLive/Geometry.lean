import AstraLive.Encode
import AstraLive.Divide
import AstraLive.Strict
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

theorem geometry_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) [Nontrivial G] :
    let L := fun a => dist (x a) (x 0)
    let E := fun a b => a ≠ 0 ∧ b ≠ 0 ∧ L (a-b) = L a + L b
    (∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c) ∧
    ∃ (P : Set G) (C : G → Set G), (∀ a, a ∈ P ↔ -a ∈ P) ∧
      (∀ a b, E a b → (a ∈ P ↔ b ∉ P)) ∧
      (∀ a, C (-a) = C a) ∧ (∀ a b, E a b → C a = C b) ∧ (∀ a b, E a b → C a ≠ ∅) ∧
      ∀ a b, C a = C b → C a ≠ ∅ → a ∈ P → b ∉ P → E a b := by
  classical
  intro L E
  have hshort := strict_full x hx ht ρ hr stable
  obtain ⟨h0, hp, hsym, _, hsub, _⟩ := metric_full x hx ht
  refine ⟨hshort, encode_full L h0 hp hsym hsub ?_⟩
  intro P hz hne hind hmax
  exact divide_full x hx ht ρ hr stable L (fun _ => rfl) P hz hind hmax hne hshort

end SupPeriods
