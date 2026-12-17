import AstraLive.Defs

open Finset
namespace FibSums

/-- Bound the number of edges missed by the largest star in a simple label graph.
The two hypotheses count disjoint pairs across the star and in the whole graph. -/
theorem star_deficit (d h N : ℕ) (hh : h ≤ d)
    (hstar : (d - h) * (h - 2) ≤ N) (hdis : d * (d - 2 * h) ≤ 2 * N) :
    (d - h)^2 ≤ 8 * N + 256 := by
  by_cases hd : d ≤ 16
  · have hx : d-h ≤ 16 := by omega
    have := Nat.mul_le_mul hx hx
    rw [pow_two]
    omega
  by_cases hc : 4*h ≤ d
  · have h₁ : d ≤ 2 * (d - 2 * h) := by omega
    have h₂ := Nat.mul_le_mul_left d h₁
    have h₃ := Nat.mul_le_mul (Nat.sub_le d h) (Nat.sub_le d h)
    nlinarith
  · have h₁ : d - h ≤ 8 * (h - 2) := by omega
    have h₂ := Nat.mul_le_mul_left (d-h) h₁
    nlinarith

/-- Assemble difference and sum bounds, the opposite-shift count and
the two disjoint families of collisions. -/
theorem difference_gap (m r u p t w e s d : ℤ)
    (hd : m^2 + 2*m*r - r^2 - w - e ≤ d)
    (hs : 2*s ≤ (m+r)*(m+r+1) - 2*p - 2*t)
    (hw : w ≤ 2*u + e) (ht : u ≤ t) (hp : 2*u ≤ 2*p + r) :
    (m-r)*(m+3*r) ≤ 2*(d-s) + m + 2*r + 4*e := by
  linarith

end FibSums
