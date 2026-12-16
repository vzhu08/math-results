import AstraLive.OddWallSeries
import Mathlib.Tactic.LinearCombination

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

def pairEnergy (t u v : ℂ) := oddSymbol (t*u) + oddSymbol (t*v)

def reflectedSum (t u v : ℂ) :=
  let e := pairEnergy t u v
  (1-e) * (u*v*t^2-1) / (e*t) - u - v

private def pairPoly (s p e : ℂ) :=
  e*s^2 + (1-e)*(1-p)*s + 2*p - e*(1+3*p+p^2)

private theorem pair_clear {x y : ℂ} (hx : oddRunDen x ≠ 0) (hy : oddRunDen y ≠ 0) (e : ℂ) :
    oddSymbol x + oddSymbol y = e ↔ pairPoly (x+y) (x*y) e = 0 := by
  rw [oddSymbol, oddSymbol, show oddDenominator x = oddRunDen x by rfl,
    show oddDenominator y = oddRunDen y by rfl, div_add_div _ _ hx hy,
    div_eq_iff (mul_ne_zero hx hy), ← sub_eq_zero]
  unfold pairPoly oddRunDen
  ring_nf

/-- The second branch has exactly the same bulk energy as the first. -/
theorem reflected_energy {t u v a b : ℂ} (ht : t ≠ 0) (he : pairEnergy t u v ≠ 0)
    (hu : oddRunDen (t*u) ≠ 0) (hv : oddRunDen (t*v) ≠ 0)
    (ha : oddRunDen (t*a) ≠ 0) (hb : oddRunDen (t*b) ≠ 0)
    (hp : a*b = u*v) (hs : a+b = reflectedSum t u v) :
    pairEnergy t a b = pairEnergy t u v := by
  let e := pairEnergy t u v
  apply (pair_clear ha hb e).mpr
  have horig := (pair_clear hu hv e).mp rfl
  have hsum : (t*a+t*b + (t*u+t*v)) * e = (1-e) * (t*u*(t*v)-1) := by
    rw [← mul_add, hs]
    change (t*((1-e)*(u*v*t^2-1)/(e*t) - u - v) + (t*u+t*v))*e = _
    have hn : e ≠ 0 := he
    field_simp
    ring
  rw [show t*a*(t*b) = t*u*(t*v) by rw [mul_mul_mul_comm, hp, ← mul_mul_mul_comm], ← horig]
  unfold pairPoly
  linear_combination (t*a+t*b-(t*u+t*v)) * hsum

def waveD (t u : ℂ) := u / oddRunDen (t*u)
def waveF (t b u : ℂ) := waveD t u * (u-b)
def waveC (t b u v : ℂ) := waveD t u * waveD t v * (v-u) / waveD t b

/-- Both pole contributions combined, after removing the geometric factor
independent of the incoming normal multiplier. -/
def wallFactor (t : ℂ) (n : ℕ) (v : ℂ) :=
  t * waveD t v * ((jumpCoeff (n+1) : ℂ) + t*v*jumpCoeff n)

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
end YoungRuns
