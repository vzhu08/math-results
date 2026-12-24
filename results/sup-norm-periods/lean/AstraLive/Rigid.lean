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

theorem rigidity_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) :
    let W := fun y : G → Fin n → ℝ => {q : G × G × Fin n |
      q.1 ≠ q.2.1 ∧ y q.1 q.2.2 - y q.2.1 q.2.2 = dist (y q.1) (y q.2.1)}
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, (∀ g, dist (y g) (x g) < δ) → W y ⊆ W x := by
  classical
  dsimp only
  let S := (Finset.univ : Finset (G × G × Fin n)).filter fun q =>
    x q.1 q.2.2 - x q.2.1 q.2.2 ≠ dist (x q.1) (x q.2.1)
  let gap := fun q : G × G × Fin n =>
    dist (x q.1) (x q.2.1) - (x q.1 q.2.2 - x q.2.1 q.2.2)
  have hgap : ∀ q ∈ S, 0 < gap q := by
    intro q hq
    have hne := (Finset.mem_filter.mp hq).2
    have hc := dist_le_pi_dist (x q.1) (x q.2.1) q.2.2
    rw [Real.dist_eq] at hc
    have hle := (le_abs_self _).trans hc
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, 5 * δ ≤ gap q := by
    by_cases hs : S.Nonempty
    · obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image S gap hs
      refine ⟨gap q / 5, by have := hgap q hq; positivity, ?_⟩
      intro r hr
      linarith [hmin r hr]
    · refine ⟨1, by norm_num, ?_⟩
      intro q hq
      exact (hs ⟨q, hq⟩).elim
  obtain ⟨δ, hδ, hsmall⟩ := hd
  refine ⟨δ, hδ, ?_⟩
  intro y hy q hq
  change q.1 ≠ q.2.1 ∧
    y q.1 q.2.2 - y q.2.1 q.2.2 = dist (y q.1) (y q.2.1) at hq
  refine ⟨hq.1, ?_⟩
  by_contra hne
  have hs : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hg := hsmall q hs
  dsimp only [gap] at hg
  have hc (g : G) : |y g q.2.2 - x g q.2.2| < δ := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (dist_le_pi_dist (y g) (x g) q.2.2) (hy g)
  have ha := (abs_lt.mp (hc q.1)).2
  have hb := (abs_lt.mp (hc q.2.1)).1
  have h₁ := dist_triangle (x q.1) (y q.1) (x q.2.1)
  have h₂ := dist_triangle (y q.1) (y q.2.1) (x q.2.1)
  rw [dist_comm (x q.1) (y q.1)] at h₁
  linarith [hq.2, hy q.1, hy q.2.1]

end SupPeriods
