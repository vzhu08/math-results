import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PairLaw

theorem query (r Q L A G : ℝ) (hr : 0 ≤ r)
    (pos : ∀ t : ℝ, 0 ≤ Q - 2*t*L + t^2)
    (small : Q ≤ 4*r^2)
    (low : -r ≤ A-G) (high : A-G ≤ r) :
    -3*r ≤ (L+A)-G ∧ (L+A)-G ≤ 3*r := by
  have hsq : L^2 ≤ 4*r^2 := by
    have h := pos L
    rw [show Q - 2*L*L + L^2 = Q - L^2 by ring] at h
    exact le_trans (sub_nonneg.mp h) small
  have hlow : -2*r ≤ L := by
    apply le_of_not_gt
    intro h
    have h₁ : 0 < -L - 2*r := by linarith only [h]
    have h₂ : 0 < -L + 2*r := by linarith only [hr, h]
    have hp := mul_pos h₁ h₂
    rw [show (-L - 2*r)*(-L + 2*r) = L^2 - 4*r^2 by ring] at hp
    exact (not_lt_of_ge hsq) (sub_pos.mp hp)
  have hhigh : L ≤ 2*r := by
    apply le_of_not_gt
    intro h
    have h₁ : 0 < L - 2*r := by linarith only [h]
    have h₂ : 0 < L + 2*r := by linarith only [hr, h]
    have hp := mul_pos h₁ h₂
    rw [show (L - 2*r)*(L + 2*r) = L^2 - 4*r^2 by ring] at hp
    exact (not_lt_of_ge hsq) (sub_pos.mp hp)
  constructor
  · linarith only [hlow, low]
  · linarith only [hhigh, high]

theorem packing (s d e u v b : ℝ) (hs : 0 < s)
    (sep : 31*s < d) (coord : 2*d ≤ e)
    (hu : u ≤ 3*s) (hv : v ≤ 3*s)
    (energy : e-b ≤ 4*(u+v)) :
    38*s < b := by
  linarith

end PairLaw
