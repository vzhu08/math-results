import AstraLive.Profile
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

theorem translate_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) :
    ∀ f : G → ℝ, (∀ u v, dist (x u) (x v) ≤ f u + f v) →
      (∀ u, ∃ v, dist (x u) (x v) = f u + f v) →
    let y := fun (a : G) (i : Fin n) =>
      Finset.univ.sup' Finset.univ_nonempty (fun u => x u i - f (u-a))
    (∀ a, dist (y a) (x a) = f 0) ∧
      (∀ a b, dist (y a) (y b) =
        Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+(a-b)) - f v|)) := by
  intro f hf he y
  let F := fun a u : G => f (u - a)
  have hF : ∀ a, (∀ u v, dist (x u) (x v) ≤ F a u + F a v) ∧
      (∀ u, ∃ v, dist (x u) (x v) = F a u + F a v) := by
    intro a
    constructor
    · intro u v
      rw [← ht u v (-a)]
      simpa [F, sub_eq_add_neg] using hf (u - a) (v - a)
    · intro u
      obtain ⟨v, hv⟩ := he (u - a)
      refine ⟨v + a, ?_⟩
      rw [← ht u (v + a) (-a)]
      simpa [F, sub_eq_add_neg] using hv
  obtain ⟨h₁, h₂⟩ := profiles_full x
  constructor
  · intro a
    change dist (y a) (x a) = f 0
    have h : dist (y a) (x a) = F a a := h₁ (F a) (hF a) a
    simpa [F] using h
  · intro a b
    have h : dist (y a) (y b) = dist (F a) (F b) :=
      h₂ (F a) (F b) (hF a) (hF b)
    rw [h]
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun v : G => |f (v + (a - b)) - f v|)
    have hD : ∀ v, |f (v + (a - b)) - f v| ≤ D := by
      intro v
      exact Finset.le_sup' (fun w => |f (w + (a - b)) - f w|)
        (Finset.mem_univ v)
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    apply le_antisymm
    · apply (dist_pi_le_iff hD0).2
      intro u
      rw [Real.dist_eq, abs_sub_comm]
      have hu := hD (u - a)
      rw [show u - a + (a - b) = u - b by abel] at hu
      exact hu
    · apply Finset.sup'_le
      intro v _
      have hv := (dist_pi_le_iff (dist_nonneg (x := F a) (y := F b))).1
        (le_refl (dist (F a) (F b))) (v + a)
      rw [Real.dist_eq, abs_sub_comm] at hv
      simpa [F, add_sub_assoc] using hv

end SupPeriods
