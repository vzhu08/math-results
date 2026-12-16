import AstraLive.OddAtCenter

/-! Cancellation on the three diagonals holds algebraically, including
where division is totalized. No choice of a root on a branch cut occurs. -/
noncomputable section
namespace YoungRuns

theorem ampC_diag (t x : ℂ) : ampC t x x = 0 := by simp [ampC, waveC]

theorem ampC_swap (t x y : ℂ) : ampC t y x = -ampC t x y := by
  rw [ampC, outer_swap, waveC_swap, ampC]

theorem wave_diag (t x y : ℂ) : wave t x x y = 0 := by
  funext i j
  simp only [wave, packet, amplitudeI, amplitudeJ, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply, smul_eq_mul, inner_swap t x y, outer_swap t x y,
    ampC_diag, ampC_swap t x y]
  ring

theorem residual_diag (t x y : ℂ) : residual t x x y = 0 := by
  funext i j
  simp only [residual, remnant, amplitudeI, amplitudeJ, Pi.smul_apply, Pi.add_apply,
    Pi.zero_apply, smul_eq_mul, inner_swap t x y, outer_swap t x y, ampC_diag,
    ampC_swap t x y]
  ring

theorem wave_rotate (t x y z : ℂ) : wave t y z x = wave t x y z := by
  unfold wave
  rw [add_comm _ (packet t x y z), ← add_assoc]

theorem residual_rotate (t x y z : ℂ) : residual t y z x = residual t x y z := by
  unfold residual
  rw [add_comm _ (remnant t x y z), ← add_assoc]

def Coincidence (x y z : ℂ) := x = y ∨ y = z ∨ z = x

theorem wave_vanish (t : ℂ) {x y z : ℂ} (h : Coincidence x y z) : wave t x y z = 0 := by
  rcases h with rfl | rfl | rfl
  · exact wave_diag _ _ _
  · rw [← wave_rotate, wave_diag]
  · rw [wave_rotate, wave_diag]

theorem residual_vanish (t : ℂ) {x y z : ℂ} (h : Coincidence x y z) :
    residual t x y z = 0 := by
  rcases h with rfl | rfl | rfl
  · exact residual_diag _ _ _
  · rw [← residual_rotate, residual_diag]
  · rw [residual_rotate, residual_diag]

end YoungRuns
