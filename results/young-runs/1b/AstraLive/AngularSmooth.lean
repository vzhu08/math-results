import AstraLive.ExpansionLift
import AstraLive.SmoothInverse

/-! Smooth parametrization of the two nonsingular angular integrals.
The two opposite rays are combined before radial integration. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[fun_prop] theorem smooth_ofReal : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

def bothRays (H : ℝ × ℝ × ℝ → E) (p : ℝ × ℝ) :=
  ∫ w in (0 : ℝ)..1, H (p.1,p.2,w) + H (-p.1,p.2,w)

theorem bothRays_even (H : ℝ × ℝ × ℝ → E) (t r : ℝ) :
    bothRays H (-t,r) = bothRays H (t,r) := by
  unfold bothRays
  simp only [neg_neg, add_comm]

theorem smooth_bothRays {H : ℝ × ℝ × ℝ → E} (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (bothRays H) := by
  unfold bothRays
  apply smooth_integrate_unit
  unfold Function.uncurry
  fun_prop

theorem bothRays_smul {H J : ℝ × ℝ × ℝ → E} {r t a b : ℝ} (z : ℝ)
    (h : ∀ i ∈ ({r,-r} : Set ℝ), ∀ w ∈ Icc (0 : ℝ) 1, H (i,t,w) = z • J (i*a,b,w)) :
    bothRays H (r,t) = z • bothRays J (r*a,b) := by
  unfold bothRays
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w hw
  have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
  dsimp only
  rw [h r (by simp) w hw', h (-r) (by simp) w hw', neg_mul, smul_add]

structure AngularData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  D : ℝ → ℂ
  Q : ℝ × ℝ × ℝ → ℂ
  N : ℝ × ℝ × ℝ → E
  smD : ContDiff ℝ ∞ D
  smQ : ContDiff ℝ ∞ Q
  smN : ContDiff ℝ ∞ N
  k : ℝ
  hk : 0 < k
  gap : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2*k ≤ (D s).re ∧
    ∀ r : ℝ, |r| ≤ 1 → ∀ w ∈ Icc (0 : ℝ) 1, 2*k ≤ (Q (s,r,w)).re

namespace AngularData
variable (P : AngularData E)

def outerFn (p : ℝ × ℝ × ℝ) :=
  let r := p.1
  let y := p.2.1
  let w := p.2.2
  let s := r^2*y
  regularInverse P.k ((y : ℂ) * P.D s + P.Q (s,r,w)) • P.N (s,r,w)

def innerFn (p : ℝ × ℝ × ℝ) :=
  let t := p.1
  let y := p.2.1
  let w := p.2.2
  let s := t^2
  (y^7 : ℝ) • regularInverse P.k (P.D s + ((y^2 : ℝ) : ℂ) * P.Q (s,t*y,w)) •
    P.N (s,t*y,w)

def outer := bothRays P.outerFn
def innerPart := bothRays P.innerFn

theorem smooth_outer : ContDiff ℝ ∞ P.outer := by
  have hD := P.smD
  have hQ := P.smQ
  have hN := P.smN
  have hi := smooth_regularInverse P.hk
  apply smooth_bothRays
  unfold outerFn
  dsimp only
  fun_prop

theorem smooth_innerPart : ContDiff ℝ ∞ P.innerPart := by
  have hD := P.smD
  have hQ := P.smQ
  have hN := P.smN
  have hi := smooth_regularInverse P.hk
  apply smooth_bothRays
  unfold innerFn
  dsimp only
  fun_prop

def leading := ∫ w in (0 : ℝ)..1, P.N (0,0,w)

theorem axis {c d : ℝ} (hc : 2*P.k ≤ c) (hd : 0 ≤ d) (hD : P.D 0 = (d : ℂ))
    (hQ : ∀ w ∈ Icc (0 : ℝ) 1, P.Q (0,0,w) = (c : ℂ)) :
    AxisRelation P.outer c d ((2 : ℝ) • P.leading) := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
  have hp : 0 < y := hy
  have hg : 2*P.k ≤ c + d*y := hc.trans (le_add_of_nonneg_right (mul_nonneg hd hp.le))
  have hn : 0 < c + d*y := lt_of_lt_of_le (mul_pos (by norm_num) P.hk) hg
  unfold outer bothRays leading
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro w hw
  have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
  simp only [outerFn, neg_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, hD, hQ w hw',
    show (y : ℂ)*d + (c : ℂ) = ((c+d*y : ℝ) : ℂ) by push_cast; ring,
    regularInverse_eq P.hk (show 2*P.k ≤ ((c+d*y : ℝ) : ℂ).re by simpa using hg)]
  rw [smul_add, ← Complex.coe_smul, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hn.ne'), two_smul]

end AngularData
end YoungRuns
