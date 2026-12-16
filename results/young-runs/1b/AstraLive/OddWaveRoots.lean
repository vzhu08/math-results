import AstraLive.OddPlaneWave
import Mathlib.Analysis.Complex.SqrtDeriv

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

def rootDisc (t u v : ℂ) := (reflectedSum t u v)^2 - 4*u*v
def innerRoot (t u v : ℂ) := (reflectedSum t u v + Complex.sqrt (rootDisc t u v))/2
def outerRoot (t u v : ℂ) := (reflectedSum t u v - Complex.sqrt (rootDisc t u v))/2

theorem root_sum (t u v : ℂ) : innerRoot t u v + outerRoot t u v = reflectedSum t u v := by
  unfold innerRoot outerRoot
  ring

theorem root_product (t u v : ℂ) : innerRoot t u v * outerRoot t u v = u*v := by
  have hs (z : ℂ) : (Complex.sqrt z)^2 = z := by
    rw [Complex.sqrt, ← Complex.cpow_mul_nat]
    norm_num
  unfold innerRoot outerRoot
  have hd := hs (rootDisc t u v)
  unfold rootDisc at hd ⊢
  linear_combination (-1/4 : ℂ) * hd

theorem outer_swap (t u v : ℂ) : outerRoot t v u = outerRoot t u v := by
  have he : pairEnergy t v u = pairEnergy t u v := add_comm _ _
  have hr : reflectedSum t v u = reflectedSum t u v := by
    simp only [reflectedSum, he]
    ring
  unfold outerRoot rootDisc
  rw [hr, show 4*v*u = 4*u*v by ring]

theorem inner_swap (t u v : ℂ) : innerRoot t v u = innerRoot t u v := by
  have he : pairEnergy t v u = pairEnergy t u v := add_comm _ _
  have hr : reflectedSum t v u = reflectedSum t u v := by
    simp only [reflectedSum, he]
    ring
  unfold innerRoot rootDisc
  rw [hr, show 4*v*u = 4*u*v by ring]

structure PairSafe (t u v : ℂ) : Prop where
  energy : pairEnergy t u v ≠ 0
  small : ‖t*innerRoot t u v‖ ≤ 1/2
  den : oddRunDen (t*outerRoot t u v) ≠ 0
  exterior : outerRoot t u v ≠ 0

structure TripleSafe (t x y z : ℂ) : Prop where
  nonzero : t ≠ 0
  product : x*y*z = 1
  nx : ‖t*x‖ ≤ 1/2
  ny : ‖t*y‖ ≤ 1/2
  nz : ‖t*z‖ ≤ 1/2
  xy : PairSafe t x y
  yz : PairSafe t y z
  zx : PairSafe t z x

variable {t x y z : ℂ}

theorem PairSafe.nonzero (h : PairSafe t x y) : waveD t (outerRoot t x y) ≠ 0 :=
  div_ne_zero h.exterior h.den

theorem PairSafe.equal (h : PairSafe t x y) (ht : t ≠ 0)
    (hx : ‖t*x‖ ≤ 1/2) (hy : ‖t*y‖ ≤ 1/2) :
    pairEnergy t (innerRoot t x y) (outerRoot t x y) = pairEnergy t x y :=
  reflected_energy ht h.energy (den_unit_closed hx).ne_zero (den_unit_closed hy).ne_zero
    (den_unit_closed h.small).ne_zero h.den (root_product ..) (root_sum ..)

theorem TripleSafe.rotate (h : TripleSafe t x y z) : TripleSafe t y z x :=
  ⟨h.nonzero, by rw [← h.product]; ring, h.ny, h.nz, h.nx, h.yz, h.zx, h.xy⟩

theorem symbol_rotate (t x y z : ℂ) : symbol t y z x = symbol t x y z := by
  unfold symbol
  ring

end
end YoungRuns
