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

theorem profiles_full {G : Type} [Fintype G] [Nonempty G] {n : ℕ} (x : G → Fin n → ℝ) :
    let P := fun f : G → ℝ => (∀ u v, dist (x u) (x v) ≤ f u + f v) ∧
      (∀ u, ∃ v, dist (x u) (x v) = f u + f v)
    let Y := fun (f : G → ℝ) (i : Fin n) =>
      Finset.univ.sup' Finset.univ_nonempty (fun u => x u i - f u)
    (∀ f, P f → ∀ u, dist (Y f) (x u) = f u) ∧
    (∀ f h, P f → P h → dist (Y f) (Y h) = dist f h) := by
  intro P Y
  have hnonneg : ∀ f, P f → ∀ u, 0 ≤ f u := by
    intro f hf u
    have h := hf.1 u u
    rw [dist_self] at h
    linarith
  have hbound : ∀ f, P f → ∀ u, dist (Y f) (x u) ≤ f u := by
    intro f hf u
    apply (dist_pi_le_iff (hnonneg f hf u)).2
    intro i
    rw [Real.dist_eq, abs_le]
    constructor
    · have h : x u i - f u ≤ Y f i :=
        Finset.le_sup' (fun v => x v i - f v) (Finset.mem_univ u)
      linarith
    · suffices Y f i ≤ x u i + f u by linarith
      apply Finset.sup'_le
      intro v _
      have h := (dist_pi_le_iff (dist_nonneg (x := x v) (y := x u))).1
        (le_refl (dist (x v) (x u))) i
      rw [Real.dist_eq] at h
      have h' := (abs_le.mp (h.trans (hf.1 v u))).2
      linarith
  have heq : ∀ f, P f → ∀ u, dist (Y f) (x u) = f u := by
    intro f hf u
    apply le_antisymm (hbound f hf u)
    obtain ⟨v, hv⟩ := hf.2 u
    have ht := dist_triangle (x u) (Y f) (x v)
    rw [dist_comm (x u) (Y f), hv] at ht
    linarith [hbound f hf v]
  refine ⟨heq, ?_⟩
  intro f h hf hh
  have hmax : ∀ (a b : G → ℝ) (i : Fin n),
      Y a i ≤ Y b i + dist a b := by
    intro a b i
    apply Finset.sup'_le
    intro u _
    have hu : x u i - b u ≤ Y b i :=
      Finset.le_sup' (fun v => x v i - b v) (Finset.mem_univ u)
    have hd := (dist_pi_le_iff (dist_nonneg (x := a) (y := b))).1
      (le_refl (dist a b)) u
    rw [Real.dist_eq] at hd
    linarith [(abs_le.mp hd).1]
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).2
    intro i
    rw [Real.dist_eq, abs_le]
    have h1 := hmax f h i
    have h2 := hmax h f i
    rw [dist_comm h f] at h2
    constructor <;> linarith
  · apply (dist_pi_le_iff dist_nonneg).2
    intro u
    rw [Real.dist_eq, ← heq f hf u, ← heq h hh u]
    exact abs_dist_sub_le (Y f) (Y h) (x u)

end SupPeriods
