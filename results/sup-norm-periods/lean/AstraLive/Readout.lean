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

theorem readout_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (d : G) (hn : d ≠ 0) (i : Fin n)
    (w : x 0 i - x d i = dist (x 0) (x d))
    (f : G → ℝ) (small : f 0 < ρ)
    (tight : ∀ u v, dist (x u) (x v) ≤ f u + f v)
    (pairs : ∀ u, ∃ v, dist (x u) (x v) = f u + f v)
    (δ : ℝ)
    (zero : Finset.univ.sup' Finset.univ_nonempty (fun u => x u i - f u) = x 0 i - δ)
    (rise : Finset.univ.sup' Finset.univ_nonempty (fun u => x u i - f (u-d)) = x d i + δ) :
    let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
    M d = dist (x d) (x 0) - 2*δ := by
  intro M
  let y := fun (a : G) (j : Fin n) =>
    Finset.univ.sup' Finset.univ_nonempty (fun u => x u j - f (u - a))
  have hy := translate_full x hx ht f tight pairs
  have hclose : ∀ a, dist (y a) (x a) = f 0 := hy.1
  have hdist : ∀ a b, dist (y a) (y b) = M (a - b) := hy.2
  have hinv : ∀ a b t : G, dist (y (a + t)) (y (b + t)) = dist (y a) (y b) := by
    intro a b t
    rw [hdist, hdist, show a + t - (b + t) = a - b by abel]
  have hnear : ∀ a, dist (y a) (x a) < ρ := by
    intro a
    rw [hclose]
    exact small
  have hs := stable y hinv hnear 0 d (Ne.symm hn) i w
  have h0 : y 0 i = x 0 i - δ := by
    simpa only [y, sub_zero] using zero
  have hd : y d i = x d i + δ := rise
  rw [h0, hd, dist_comm (y 0) (y d), hdist d 0, sub_zero] at hs
  rw [dist_comm (x d) (x 0)]
  linarith only [hs, w]

end SupPeriods
