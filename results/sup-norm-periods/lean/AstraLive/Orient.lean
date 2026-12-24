import AstraLive.Metric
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

theorem orient_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (d r : G) (hd : d ≠ 0)
    (add : dist (x (d+r)) (x 0) = dist (x d) (x 0) + dist (x r) (x 0)) :
    ∃ i : Fin n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      s*x 0 i - s*x d i = dist (x d) (x 0) ∧
      s*x (-r) i - s*x d i = dist (x (d+r)) (x 0) := by
  have hr : dist (x (-r)) (x 0) = dist (x r) (x 0) :=
    (metric_full x hx ht).2.2.1 r
  have htotal : dist (x (-r)) (x d) = dist (x (d+r)) (x 0) := by
    rw [dist_comm, ← ht d (-r) r, neg_add_cancel]
  have hp : 0 < dist (x (-r)) (x d) := by
    rw [htotal, add]
    exact add_pos_of_pos_of_nonneg (dist_pos.mpr (fun h => hd (hx h))) dist_nonneg
  have hex : ∃ i : Fin n, dist (x (-r)) (x d) ≤ dist (x (-r) i) (x d i) := by
    by_contra h
    apply (lt_irrefl (dist (x (-r)) (x d)))
    apply (dist_pi_lt_iff hp).mpr
    intro i
    exact lt_of_not_ge (fun h' => h ⟨i, h'⟩)
  obtain ⟨i, hi⟩ := hex
  have bound (a b : G) : |x a i - x b i| ≤ dist (x a) (x b) := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (x a) (x b))) i
  have h₁ := bound 0 d
  rw [dist_comm (x 0) (x d)] at h₁
  have h₂ := bound (-r) 0
  rw [hr] at h₂
  rw [htotal, Real.dist_eq] at hi
  rcases le_total (x d i) (x (-r) i) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    refine ⟨i, 1, Or.inl rfl, ?_, ?_⟩ <;>
      linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
    refine ⟨i, -1, Or.inr rfl, ?_, ?_⟩ <;>
      linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).1]

end SupPeriods
