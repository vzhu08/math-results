import AstraLive.OddWaveRoots
import AstraLive.OddResponse

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

def ampF (t x y : ℂ) := waveF t (outerRoot t x y) x
def ampC (t x y : ℂ) := waveC t (outerRoot t x y) x y
def ordinary (t x y z : ℂ) := ampF t x y * ampF t x z * ampF t y z
def amplitudeI (t x y z : ℂ) := ampC t x y * ampF t x z * ampF t y z
def amplitudeJ (t x y z : ℂ) := ampF t x y * ampF t x z * ampC t y z

/-- One positive permutation, one negative permutation and the two
evanescent terms. Rotate (x,y,z) twice to obtain the full signed sum. -/
def packet (t x y z : ℂ) : FieldQ :=
  ordinary t x y z • plane x z - ordinary t y x z • plane y z +
    amplitudeI t x y z • plane (innerRoot t x y) z +
    amplitudeJ t x y z • plane x (outerRoot t y z)

def remnant (t x y z : ℂ) : FieldQ :=
  amplitudeI t x y z • defectJ t (innerRoot t x y) z +
  amplitudeJ t x y z • defectI t (innerRoot t y z) (outerRoot t y z)

def waveScale (t : ℂ) := (ampF t 1 1 ^ 3)⁻¹

def wave (t x y z : ℂ) : FieldQ := waveScale t •
  (packet t x y z + packet t y z x + packet t z x y)

def residual (t x y z : ℂ) : FieldQ := waveScale t •
  (remnant t x y z + remnant t y z x + remnant t z x y)

variable {t x y z : ℂ}

theorem Response.congr {l : ℂ} {f g h : FieldQ} (r : Response t l f g) (e : g = h) :
    Response t l f h := e ▸ r

private theorem first_wall (h : PairSafe t x y) (z : ℂ) :
    ordinary t x y z • defectI t y z - ordinary t y x z • defectI t x z +
      amplitudeI t x y z • defectI t (outerRoot t x y) z = (0 : FieldQ) := by
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    ordinary, amplitudeI, ampC, ampF, outer_swap t x y, defectI]
  linear_combination
    waveF t (outerRoot t x z) x * waveF t (outerRoot t y z) y * z⁻¹^j * (t*z⁻¹)^i *
      reflection_cancel t (outerRoot t x y) x y h.nonzero i

private theorem second_wall (x : ℂ) (h : PairSafe t y z) :
    ordinary t x y z • defectJ t x z - ordinary t x z y • defectJ t x y +
      amplitudeJ t x y z • defectJ t x (outerRoot t y z) = (0 : FieldQ) := by
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    ordinary, amplitudeJ, ampC, ampF, outer_swap t y z, defectJ]
  linear_combination
    waveF t (outerRoot t x y) x * waveF t (outerRoot t x z) x * x^i * t^j *
      reflection_cancel t (outerRoot t y z) y z h.nonzero j

private def flux (t x y z : ℂ) : FieldQ := ordinary t x z y • defectJ t x y

private theorem packet_response (h : TripleSafe t x y z) :
    Response t (symbol t x y z) (packet t x y z)
      (remnant t x y z + (flux t x y z - flux t y z x)) := by
  have hx := (den_unit_closed h.nx).ne_zero
  have hy := (den_unit_closed h.ny).ne_zero
  have hz := (den_unit_closed h.nz).ne_zero
  have hp : PlaneConditions t x y z := ⟨h.product, h.nx, hy, hz⟩
  have hn : PlaneConditions t y x z := ⟨by rw [mul_comm y, h.product], h.ny, hx, hz⟩
  have hi : PlaneConditions t (innerRoot t x y) (outerRoot t x y) z :=
    ⟨by rw [root_product, h.product], h.xy.small, h.xy.den, hz⟩
  have hj : PlaneConditions t x (innerRoot t y z) (outerRoot t y z) :=
    ⟨by rw [mul_assoc, root_product, ← mul_assoc, h.product], h.nx,
      (den_unit_closed h.yz.small).ne_zero, h.yz.den⟩
  have en : symbol t y x z = symbol t x y z := by unfold symbol; ring
  have ei : symbol t (innerRoot t x y) (outerRoot t x y) z = symbol t x y z := by
    unfold symbol
    rw [show oddSymbol _ + oddSymbol _ = _ from h.xy.equal h.nonzero h.nx h.ny]
    rfl
  have ej : symbol t x (innerRoot t y z) (outerRoot t y z) = symbol t x y z := by
    unfold symbol
    rw [add_assoc, show oddSymbol _ + oddSymbol _ = _ from h.yz.equal h.nonzero h.ny h.nz,
      add_assoc (oddSymbol (t*x)) (oddSymbol (t*y))]
    rfl
  have hr := ((((Response.basic hp rfl).scale (ordinary t x y z)).sub
    ((Response.basic hn en).scale (ordinary t y x z))).add
    ((Response.basic hi ei).scale (amplitudeI t x y z))).add
    ((Response.basic hj ej).scale (amplitudeJ t x y z))
  refine hr.congr ?_
  rw [← add_zero (remnant _ _ _ _ + _), ← first_wall h.xy z,
    ← add_zero (remnant _ _ _ _ + _ + _), ← second_wall x h.yz]
  unfold remnant flux
  simp only [smul_add]
  abel

/-- The signed sum has only the two exponentially decreasing residual
terms per cyclic ordering. This is the pointwise two-wall identity. -/
theorem two_walls (h : TripleSafe t x y z) :
    Response t (symbol t x y z) (wave t x y z) (residual t x y z) := by
  have h₁ := packet_response h
  have h₂ := packet_response h.rotate
  have h₃ := packet_response h.rotate.rotate
  rw [symbol_rotate t x y z] at h₂
  rw [symbol_rotate t y z x, symbol_rotate t x y z] at h₃
  apply Response.scale
  refine ((h₁.add h₂).add h₃).congr ?_
  abel

end
end YoungRuns
