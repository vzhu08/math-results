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

theorem diagonal_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (u h k v : G) (hne : u ≠ v)
    (ah : dist (x u) (x v) = dist (x u) (x h) + dist (x h) (x v))
    (ak : dist (x u) (x v) = dist (x u) (x k) + dist (x k) (x v)) :
    ∃ i : Fin n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y ∈ ({h,k} : Set G), s*x u i - s*x y i = dist (x u) (x y) ∧
        s*x y i - s*x v i = dist (x y) (x v) := by
  have hp : 0 < dist (x u) (x v) := dist_pos.mpr (hx.ne hne)
  have hex : ∃ i : Fin n, dist (x u) (x v) ≤ dist (x u i) (x v i) := by
    by_contra hn
    apply lt_irrefl (dist (x u) (x v))
    exact (dist_pi_lt_iff hp).mpr fun i => lt_of_not_ge fun hi => hn ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  rw [Real.dist_eq] at hi
  have horient : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      dist (x u) (x v) ≤ s * x u i - s * x v i := by
    rcases le_total (x v i) (x u i) with hpos | hneg
    · rw [abs_of_nonneg (sub_nonneg.mpr hpos)] at hi
      exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hi⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hneg)] at hi
      exact ⟨-1, Or.inr rfl, by linarith only [hi]⟩
  obtain ⟨s, hs, huv⟩ := horient
  have hbound (a b : G) : s * x a i - s * x b i ≤ dist (x a) (x b) := by
    have hc : dist (x a i) (x b i) ≤ dist (x a) (x b) :=
      (dist_pi_le_iff dist_nonneg).mp (le_refl (dist (x a) (x b))) i
    rw [Real.dist_eq] at hc
    obtain ⟨hl, hr⟩ := abs_le.mp hc
    rcases hs with rfl | rfl <;> linarith only [hl, hr]
  refine ⟨i, s, hs, ?_⟩
  intro y hy
  have hpath : dist (x u) (x v) = dist (x u) (x y) + dist (x y) (x v) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ah
    · exact ak
  constructor <;> linarith only [huv, hpath, hbound u y, hbound y v]

end SupPeriods
