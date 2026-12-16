import AstraLive.YoungRuns1a.WallSeries
import Mathlib.Tactic.LinearCombination

namespace YoungRuns1a
noncomputable section

def pairEnergy (t u v : ℂ) := runKernel (t*u) + runKernel (t*v)

def reflectedSum (t u v : ℂ) :=
  let e := pairEnergy t u v
  (e + u*v*t^2*(e-1)) / (t*(e-1)) - u - v

private def pairPoly (s p e : ℂ) :=
  (1-e)*s^2 + (e+p*(e-1))*s + (2-e)*p*(p-1) - e

private theorem pair_clear {x y : ℂ} (hx : runDen x ≠ 0) (hy : runDen y ≠ 0) (e : ℂ) :
    runKernel x + runKernel y = e ↔ pairPoly (x+y) (x*y) e = 0 := by
  rw [runKernel, runKernel, ← sq_denom x, ← sq_denom y, div_add_div _ _ hx hy,
    div_eq_iff (mul_ne_zero hx hy), ← sub_eq_zero]
  unfold pairPoly runDen
  ring_nf
where
  sq_denom (z : ℂ) : runDen z = 1-z+z^2 := by rw [runDen, sq]

/-- The second branch has exactly the same bulk energy as the first. -/
theorem reflected_energy {t u v a b : ℂ} (ht : t ≠ 0) (he : pairEnergy t u v ≠ 1)
    (hu : runDen (t*u) ≠ 0) (hv : runDen (t*v) ≠ 0)
    (ha : runDen (t*a) ≠ 0) (hb : runDen (t*b) ≠ 0)
    (hp : a*b = u*v) (hs : a+b = reflectedSum t u v) :
    pairEnergy t a b = pairEnergy t u v := by
  let e := pairEnergy t u v
  apply (pair_clear ha hb e).mpr
  have horig := (pair_clear hu hv e).mp rfl
  have hsum : (t*a+t*b + (t*u+t*v)) * (e-1) = e + t*u*(t*v)*(e-1) := by
    rw [← mul_add, hs]
    change (t*((e + u*v*t^2*(e-1)) / (t*(e-1)) - u - v) + (t*u+t*v)) * (e-1) = _
    have hn : e-1 ≠ 0 := sub_ne_zero.mpr he
    field_simp
    ring
  rw [show t*a*(t*b) = t*u*(t*v) by rw [mul_mul_mul_comm, hp, ← mul_mul_mul_comm], ← horig]
  unfold pairPoly
  linear_combination (t*u+t*v-(t*a+t*b)) * hsum

def waveD (t u : ℂ) := u / runDen (t*u)
def waveF (t b u : ℂ) := waveD t u * (u-b)
def waveC (t b u v : ℂ) := waveD t u * waveD t v * (v-u) / waveD t b

/-- Both pole contributions combined, after removing the geometric factor
independent of the incoming normal multiplier. -/
def wallFactor (t : ℂ) (n : ℕ) (v : ℂ) :=
  t * waveD t v * ((cycleCoeff (n+1) : ℂ) - t*v*cycleCoeff n)

theorem defect_factor (t v : ℂ) (n : ℕ) :
    wallDefect (t*v) n = (t*v)^n * wallFactor t n v := by
  unfold wallDefect wallFactor waveD
  rw [pow_succ]
  ring

theorem reflection_cancel (t b u v : ℂ) (hb : waveD t b ≠ 0) (n : ℕ) :
    waveF t b u * wallFactor t n v - waveF t b v * wallFactor t n u +
      waveC t b u v * wallFactor t n b = 0 := by
  unfold waveF waveC wallFactor
  field_simp
  ring

theorem waveC_swap (t b u v : ℂ) : waveC t b v u = -waveC t b u v := by
  unfold waveC
  ring

end
end YoungRuns1a
