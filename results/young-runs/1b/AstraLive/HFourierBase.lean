import AstraLive.PeerAngles
import AstraLive.HPositiveData
import AstraLive.OddWallExtension

/-! Both Fourier proofs use the same ambient lattice, coordinate
conventions, and continuous bilinear test. These are definitional
equalities, checked against the local 1a sources pinned in shared.py.
The spectral parameter, reflections, and jumps below are for H. -/
noncomputable section
namespace YoungRuns1b
open YoungRuns1a

export YoungRuns (waveScale ampF ampC waveC ordinary amplitudeI amplitudeJ wave packet residual
  symbol innerRoot outerRoot plane Center criticalH Response jumpTerm oddRunWeight oddWalkKernel
  kernelH run_entry critical_energy criticalH_positive criticalH_norm flipTest oddCritical_half
  norm_jumpCoeff fieldAction restrictQ compress_oddRunWeight outer_center_ne inner_small
  wave_vanish residual_vanish scale_center eventually_waves)

theorem same_project : YoungRuns.projectQ = projectQ := rfl
theorem same_energy : YoungRuns.energy = energy := rfl
theorem same_translate (d : Point) : YoungRuns.translate d = translate d := rfl
theorem same_test (v : Lattice) : YoungRuns.flipTest v = test v := rfl
theorem same_direction (i : Fin 3) : YoungRuns.direction i = step i := rfl
theorem same_displacement (i : Fin 3) (n : ℕ) :
    YoungRuns.displacement i n = displacement i n := rfl

def L (t : ℂ) : Operator := kernelH t
def radialT (s : ℝ) := ((criticalH - s : ℝ) : ℂ)

theorem radiusH_le {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (1/2)) : ‖radialT s‖ ≤ 1/2 := by
  rw [radialT,Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hs.1,hs.2,criticalH_positive,oddCritical_half]

theorem jump_bound {t : ℂ} (ht : ‖t‖ ≤ 1/2) (n : ℕ) : ‖jumpTerm t n‖ ≤ (5/6:ℝ)^(n+1) := by
  rw [jumpTerm,norm_mul,norm_pow,show (5/6:ℝ) = 1/2 * (5/3) by norm_num,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht _) (norm_jumpCoeff _) (norm_nonneg _)
    (by positivity)

end YoungRuns1b
