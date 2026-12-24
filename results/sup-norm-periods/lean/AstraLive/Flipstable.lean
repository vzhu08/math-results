import AstraLive.Reflect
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

theorem flipstable_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (j : Fin n) :
    let R := fun z : Fin n → ℝ => fun i => if i = j then -z i else z i
    ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (R (x a)) < ρ) → ∀ a b, a ≠ b → ∀ i,
      R (x a) i - R (x b) i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b) := by
  intro R y hyt hy a b hab i hi
  have hinv : Function.Involutive R := (reflect_full j).1
  have hd : ∀ u v, dist (R u) (R v) = dist u v := (reflect_full j).2
  have ht' : ∀ a b t : G,
      dist (R (y (a+t))) (R (y (b+t))) = dist (R (y a)) (R (y b)) := by
    intro a b t
    rw [hd, hd, hyt]
  have hy' : ∀ a, dist (R (y a)) (x a) < ρ := by
    intro a
    have h := hd (y a) (R (x a))
    rw [hinv (x a)] at h
    rw [h]
    exact hy a
  have hs := stable (fun a => R (y a)) ht' hy'
  by_cases hij : i = j
  · subst i
    simp only [R, if_pos (rfl : j = j)] at hi
    have hba : x b j - x a j = dist (x b) (x a) := by
      rw [dist_comm (x b) (x a)]
      linarith only [hi]
    have h : R (y b) j - R (y a) j = dist (R (y b)) (R (y a)) :=
      hs b a hab.symm j hba
    rw [hd, dist_comm (y b) (y a)] at h
    simp only [R, if_pos (rfl : j = j)] at h
    linarith only [h]
  · simp only [R, if_neg hij] at hi
    have h : R (y a) i - R (y b) i = dist (R (y a)) (R (y b)) :=
      hs a b hab i hi
    rw [hd] at h
    simpa only [R, if_neg hij] using h

end SupPeriods
