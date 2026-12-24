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

theorem strictify_full {n : ℕ} {X : Type} (x : X → Fin n → ℝ) (hx : Function.Injective x) {G : Type} [AddCommGroup G]
    (T : G → X → X) (zero : ∀ u, T 0 u = u)
    (act : ∀ g h u, T (g+h) u = T g (T h u))
    (trans : ∀ u v, ∃ g, T g u = v)
    (iso : ∀ g u v, dist (x (T g u)) (x (T g v)) = dist (x u) (x v)) (y : X → Fin n → ℝ) (ε : ℝ) (pos : 0 < ε)
    (stretch : ∀ u v, u ≠ v → dist (y u) (y v) = dist (x u) (x v) + 2*ε) :
    Function.Injective y ∧
    (∀ g u v, dist (y (T g u)) (y (T g v)) = dist (y u) (y v)) ∧
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → dist (y a) (y c) < dist (y a) (y b) + dist (y b) (y c) := by
  have hinj : ∀ g, Function.Injective (T g) := by
    intro g u v h
    have h' := congrArg (T (-g)) h
    simpa only [← act, neg_add_cancel, zero] using h'
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have h := stretch u v hne
    rw [huv, dist_self] at h
    linarith [dist_nonneg (x := x u) (y := x v)]
  · intro g u v
    by_cases h : u = v
    · subst v
      simp
    · rw [stretch (T g u) (T g v) (fun he => h (hinj g he)),
        stretch u v h, iso g u v]
  · intro a b c hab hbc hac
    rw [stretch a c hac, stretch a b hab, stretch b c hbc]
    linarith [dist_triangle (x a) (x b) (x c)]

end SupPeriods
