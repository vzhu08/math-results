import AstraLive.Gap
import AstraLive.Transitions
import AstraLive.Finite
import AstraLive.Coordinate
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

theorem equality_edge_colors (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) (hm : MonotoneLevel F)
    (he : totalGap ps F = 0) (j : ℕ) (hj : j < ps.length) :
    (∀ u : List Bool, u.length+1 = ps.length →
      F (insertAt j false u) = .bottom → F (insertAt j true u) ≠ .top) ∧
    (∀ (u v : List Bool) (i l : Fin k), u.length+1 = ps.length → v.length+1 = ps.length →
      F (insertAt j false u) = .bottom → F (insertAt j true u) = .branch i →
      F (insertAt j false v) = .bottom → F (insertAt j true v) = .branch l → i = l) := by
  let p := atDefault (0 : ℝ) j ps
  let qs := removeAt j ps
  let G : List Bool → Level k := fun w =>
    match w with
    | [] => .bottom
    | b :: u => F (insertAt j b u)
  have hG : MonotoneLevel G := by
    intro u v huv
    cases huv with
    | nil => exact True.intro
    | cons hab huv => exact hm _ _ (insert_ordered j _ _ _ _ hab huv)
  have hmass (a : Level k) :
      labelMass ps F a = labelMass (p :: qs) G a := by
    exact coordinate_expectation ps j hj (fun u => if F u = a then 1 else 0)
  have heG : totalGap (p :: qs) G = 0 := by
    unfold totalGap at he ⊢
    have hs : (fun i : Fin k => labelMass ps F (.branch i)) =
        (fun i : Fin k => labelMass (p :: qs) G (.branch i)) :=
      funext fun i => hmass (.branch i)
    rw [hmass .bottom, hmass .top, hs] at he
    exact he
  obtain ⟨hp₀, hqs, hlen⟩ := coordinate_bias_data ps j hj hp
  obtain ⟨_, _, hz, _, hxx, _⟩ :=
    (strong_fkg_head_equality k p qs G hp₀.1 hp₀.2 hqs hG).mp heG
  have hlength (u : List Bool) (hu : u.length + 1 = ps.length) :
      u.length = qs.length :=
    Nat.add_right_cancel (hu.trans hlen.symm)
  constructor
  · intro u hu hu₀ hu₁
    exact (edge_mass_zero k qs G .bottom .top hqs).2.mp hz u
      (hlength u hu) ⟨hu₀, hu₁⟩
  · intro u v i l hu hv hu₀ hu₁ hv₀ hv₁
    by_contra hil
    rcases mul_eq_zero.mp (hxx i l hil) with hi | hl
    · exact (edge_mass_zero k qs G .bottom (.branch i) hqs).2.mp hi u
        (hlength u hu) ⟨hu₀, hu₁⟩
    · exact (edge_mass_zero k qs G .bottom (.branch l) hqs).2.mp hl v
        (hlength v hv) ⟨hv₀, hv₁⟩

end StrongFKG
