import AstraLive.Inherit
import AstraLive.Translate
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

theorem realize_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ) (hi : Function.Injective x)
    (tx : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b))
    (ρ : ℝ) (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b))
    (f : G → ℝ) (small : f 0 < ρ)
    (tight : ∀ u v, dist (x u) (x v) ≤ f u + f v)
    (pairs : ∀ u, ∃ v, dist (x u) (x v) = f u + f v) :
    let L := fun a => dist (x a) (x 0)
    let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
    ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b := by
  intro L M
  let y := fun (a : G) (i : Fin n) =>
    Finset.univ.sup' Finset.univ_nonempty (fun u => x u i - f (u - a))
  have htrans : (∀ a, dist (y a) (x a) = f 0) ∧
      (∀ a b, dist (y a) (y b) = M (a - b)) :=
    translate_full x hi tx f tight pairs
  have ty : ∀ a b t : G, dist (y (a + t)) (y (b + t)) = dist (y a) (y b) := by
    intro a b t
    rw [htrans.2, htrans.2, add_sub_add_right_eq_sub]
  have hsmall : ∀ a, dist (y a) (x a) < ρ := by
    intro a
    rw [htrans.1]
    exact small
  have keep := stable y ty hsmall
  have hlen : ∀ a, dist (y a) (y 0) = M a := by
    intro a
    rw [htrans.2, sub_zero]
  intro a b hab
  simpa only [hlen] using inherit_full x y hi tx ty keep a b hab

end SupPeriods
