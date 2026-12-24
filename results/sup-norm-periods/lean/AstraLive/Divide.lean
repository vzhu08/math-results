import AstraLive.Decrease
import AstraLive.Partition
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

theorem divide_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (L : G → ℝ) (length : ∀ a, L a = dist (x a) (x 0)) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (ne : P.Nonempty) (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)  :
    (∀ a, a ∈ P ↔ -a ∈ P) ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P) := by
  apply partition_full x hx ht ρ hr stable L length P hz ind maximal ne short
  intro δ η f hd he small defn gap tight pairs M d mem
  exact decrease_full x hx ht ρ hr stable L length P hz ind maximal
    δ hd f defn η he small gap tight pairs d mem

end SupPeriods
