import AstraLive.YoungRuns1a.SymbolGap
import AstraLive.AngularFormula

/-! Work in turns, with t = 1/2 - s. The smooth extension only
needs to agree with the symbol on the closed subcritical interval. -/
namespace YoungRuns1a
open Set Filter YoungRuns
open scoped Topology ContDiff ComplexConjugate
noncomputable section

@[fun_prop] theorem phase_smooth (k : ℤ) : ContDiff ℝ ∞ (phase k) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff (n := ∞))).cexp

@[fun_prop] theorem radialT_smooth : ContDiff ℝ ∞ radialT :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)

def smoothRun (z : ℂ) := z^2 * regularInverse (1/8) (runDen z)

@[fun_prop] theorem smoothRun_smooth : ContDiff ℝ ∞ smoothRun := by
  have hi := smooth_regularInverse (k := 1/8) (by norm_num)
  unfold smoothRun runDen
  fun_prop

theorem runDen_re {z : ℂ} (hz : ‖z‖ ≤ 1/2) : 2*(1/8) ≤ (runDen z).re := by
  rw [runDen,Complex.add_re,Complex.sub_re,Complex.one_re]
  have h := (Complex.abs_re_le_norm (z*z)).trans (norm_mul_le z z)
  nlinarith [neg_le_abs (z*z).re,Complex.re_le_norm z,norm_nonneg z]

theorem smoothRun_eq {z : ℂ} (hz : ‖z‖ ≤ 1/2) : smoothRun z = runKernel z := by
  rw [smoothRun,regularInverse_eq (by norm_num) (runDen_re hz),runKernel,div_eq_mul_inv,runDen,sq]

def signedG (p : ℝ × ℝ) := -smoothRun (radialT p.1 * phase 1 p.2)
def slopeG (s : ℝ) := 2*(1+radialT s) * regularInverse (1/8) (runDen (radialT s))
def quadG := divSecond (divSecond signedG)

theorem signedG_smooth : ContDiff ℝ ∞ signedG := by unfold signedG; fun_prop

theorem slopeG_smooth : ContDiff ℝ ∞ slopeG := by
  have hi := smooth_regularInverse (k := 1/8) (by norm_num)
  unfold slopeG runDen
  fun_prop

theorem quadG_smooth : ContDiff ℝ ∞ quadG :=
  smooth_divSecond (smooth_divSecond signedG_smooth)

theorem radiusG_le {s : ℝ} (hs : s ∈ Icc 0 (1/2)) : ‖radialT s‖ ≤ 1/2 := by
  rw [radialT,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
  exact sub_le_self _ hs.1

theorem signedG_eq {s : ℝ} (hs : s ∈ Icc 0 (1/2)) (u : ℝ) :
    signedG (s,u) = -runKernel (radialT s * phase 1 u) := by
  dsimp only [signedG]
  rw [smoothRun_eq (by rw [norm_mul,phase_norm,mul_one]; exact radiusG_le hs)]

theorem signedG_quad (s u : ℝ) : signedG (s,u) =
    signedG (s,0) + (u : ℂ) * divSecond signedG (s,0) + ((u^2 : ℝ) : ℂ) * quadG (s,u) := by
  rw [divSecond_spec signedG_smooth s u,
    divSecond_spec (smooth_divSecond signedG_smooth) s u, smul_add, ← mul_smul]
  rw [← add_assoc, ← Complex.coe_smul, ← Complex.coe_smul]
  simp only [smul_eq_mul, sq, quadG]

theorem constantG {s : ℝ} (hs : s ∈ Icc 0 (1/2)) :
    1 + 3 * signedG (s,0) = (s : ℂ) * slopeG s := by
  have hn := (den_unit_closed (radiusG_le hs)).ne_zero
  rw [signedG_eq hs,show phase 1 0 = 1 by simp [phase],mul_one,runKernel,slopeG,
    regularInverse_eq (by norm_num) (runDen_re (radiusG_le hs)),sq,← runDen]
  field_simp
  unfold runDen radialT
  push_cast
  ring

theorem slopeG_zero : slopeG 0 = 4 := by
  rw [slopeG,regularInverse_eq (by norm_num) (runDen_re
    (radiusG_le (s := 0) ⟨le_rfl,by norm_num⟩))]
  norm_num [runDen,radialT]

end
end YoungRuns1a
