import AstraLive.LatticeGeometric
import AstraLive.OddPoles

/-! A lattice vector represents the pointwise error after exponential
weighting by d^(i+j). All products are exact in the entire small bidisk. -/
noncomputable section
namespace YoungRuns

structure LiftQ (d : ℂ) (u : Lattice) (f : FieldQ) : Prop where
  outside : ∀ p, ¬Quadrant p → u.val p = 0
  inside : ∀ i j : ℕ, u.val (i,j) = d^(i+j) * f i j

namespace LiftQ
variable {d : ℂ} {u v : Lattice} {f g : FieldQ}

theorem add (h : LiftQ d u f) (k : LiftQ d v g) : LiftQ d (u+v) (f+g) := by
  constructor
  · intro p hp
    simp [h.outside p hp, k.outside p hp]
  · intro i j
    simp [h.inside, k.inside, mul_add]

theorem scale (c : ℂ) (h : LiftQ d u f) : LiftQ d (c • u) (c • f) := by
  constructor
  · intro p hp
    simp [h.outside p hp]
  · intro i j
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h.inside]
    ring

theorem unique (h : LiftQ d u f) (k : LiftQ d v f) : u = v := by
  apply lp.ext
  funext p
  by_cases hp : Quadrant p
  · rw [show p = ((↑p.1.toNat, ↑p.2.toNat) : LatticePoint) by
      rw [Int.toNat_of_nonneg hp.1, Int.toNat_of_nonneg hp.2], h.inside, k.inside]
  · rw [h.outside p hp, k.outside p hp]

theorem zero (h : LiftQ d u f) (he : f = 0) : u = 0 :=
  h.unique ⟨by simp, by simp [he]⟩

theorem poles {x y z w : ℂ} (a b : ℂ)
    (hx : ‖d*x‖ < 1) (hy : ‖d*y‖ < 1) (hz : ‖d*z‖ < 1) (hw : ‖d*w‖ < 1)
    (hf : ∀ i j, f i j = a * (x^i * y^j) - b * (z^i * w^j)) :
    LiftQ d (a • geometricQ (d*x) (d*y) - b • geometricQ (d*z) (d*w)) f := by
  constructor
  · intro p hp
    change a * (geometricQ (d*x) (d*y)).val p - b * (geometricQ (d*z) (d*w)).val p = 0
    rw [geometricQ_outside hx hy hp, geometricQ_outside hz hw hp, mul_zero, mul_zero, sub_zero]
  · intro i j
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      geometricQ_entry hx hy, geometricQ_entry hz hw, hf, mul_pow, pow_add]
    ring

end LiftQ

def liftJ (d t x z : ℂ) :=
  polePart t z rateP • geometricQ (d*x) (d*(t*rateP)) -
  polePart t z rateN • geometricQ (d*x) (d*(t*rateN))

def liftI (d t y z : ℂ) :=
  polePart t y rateP • geometricQ (d*(t*z⁻¹*rateP)) (d*z⁻¹) -
  polePart t y rateN • geometricQ (d*(t*z⁻¹*rateN)) (d*z⁻¹)

def liftRemnant (d t x y z : ℂ) :=
  amplitudeI t x y z • liftJ d t (innerRoot t x y) z +
  amplitudeJ t x y z • liftI d t (innerRoot t y z) (outerRoot t y z)

def liftResidual (d t x y z : ℂ) := waveScale t •
  (liftRemnant d t x y z + liftRemnant d t y z x + liftRemnant d t z x y)

variable {d t x y z : ℂ}

theorem scaled_small (hd : ‖d‖ ≤ 4/3) (hx : ‖x‖ ≤ 1/2) : ‖d*x‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_mul hd hx (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)

theorem pole_small (hd : ‖d‖ ≤ 4/3) (ht : ‖t‖ ≤ 9/20) (hx : ‖x‖ < 5/3) :
    ‖d*(t*x)‖ < 1 := by
  rw [norm_mul,norm_mul]
  calc
    _ ≤ 4/3*(9/20*‖x‖) := by gcongr
    _ < 1 := by linarith

theorem lifted_remnant (hd : ‖d‖ ≤ 4/3) (ht : ‖t‖ ≤ 9/20) (hxy : DecayingPair t x y)
    (hyz : DecayingPair t y z) :
    LiftQ d (liftRemnant d t x y z) (remnant t x y z) := by
  have hb : ‖t*(outerRoot t y z)⁻¹‖ ≤ 9/20 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hyz.2.trans (by norm_num))).trans ht
  exact ((LiftQ.poles _ _ (scaled_small hd hxy.1) (pole_small hd ht rates_small.1)
    (scaled_small hd hxy.1) (pole_small hd ht rates_small.2) (defectJ_poles _ _ _)).scale _).add
    ((LiftQ.poles _ _ (pole_small hd hb rates_small.1) (scaled_small hd hyz.2)
      (pole_small hd hb rates_small.2) (scaled_small hd hyz.2) (defectI_poles _ _ _)).scale _)

theorem lifted_residual (hd : ‖d‖ ≤ 4/3) (ht : ‖t‖ ≤ 9/20) (hxy : DecayingPair t x y)
    (hyz : DecayingPair t y z) (hzx : DecayingPair t z x) :
    LiftQ d (liftResidual d t x y z) (residual t x y z) :=
  (((lifted_remnant hd ht hxy hyz).add (lifted_remnant hd ht hyz hzx)).add
    (lifted_remnant hd ht hzx hxy)).scale _

end YoungRuns
