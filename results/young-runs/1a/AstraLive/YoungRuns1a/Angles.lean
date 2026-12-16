import AstraLive.YoungRuns1a.Bands
import AstraLive.YoungRuns1a.UniformDecay

namespace YoungRuns1a
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem sum_order3 (f : Order3 → ℂ) :
    ∑ i, f i = f .xyz + (f .yzx + (f .zxy + (f .yxz + (f .xzy + f .zyx)))) := by
  change ∑ i ∈ ({.xyz,.yzx,.zxy,.yxz,.xzy,.zyx} : Finset Order3), f i = _
  simp

theorem mode_zero (θ : Angle) : mode 0 θ = 1 := by simp [mode, phase]

theorem mode_add (p q : Point) (θ : Angle) :
    mode (p+q) θ = mode p θ * mode q θ := by
  have h (a b : ℤ) (x : ℝ) : phase (a+b) x = phase a x * phase b x := by
    simp only [phase, Int.cast_add, add_mul, Complex.exp_add]
  simp only [mode, Prod.fst_add, Prod.snd_add, h]
  ring

theorem mode_neg (p : Point) (θ : Angle) :
    mode (-p) θ = (mode p θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mode_add, neg_add_cancel, mode_zero]

theorem mode_multiple (p : Point) (n : ℕ) (θ : Angle) :
    mode (n • p) θ = mode p θ ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, mode_zero]
  | succ n ih => rw [succ_nsmul, mode_add, ih, pow_succ]

def turn (r : Order3) (i : Fin 3) := mode (direction r (step i))

def X := turn .xyz 0
def Y := turn .xyz 1
def Z := turn .xyz 2

theorem turn_norm (r : Order3) (i : Fin 3) (θ : Angle) : ‖turn r i θ‖ = 1 := mode_norm _ _
theorem turn_ne (r : Order3) (i : Fin 3) (θ : Angle) : turn r i θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [turn_norm]; exact one_ne_zero)
theorem turn_continuous (r : Order3) (i : Fin 3) : Continuous (turn r i) := mode_continuous _
theorem turn_zero (r : Order3) (i : Fin 3) : turn r i 0 = 1 := by simp [turn,mode,phase]
theorem turn_tendsto (r : Order3) (i : Fin 3) : Tendsto (turn r i) (𝓝 0) (𝓝 1) :=
  turn_zero r i ▸ (turn_continuous r i).tendsto 0

theorem turn_product (r : Order3) (θ : Angle) : turn r 0 θ * turn r 1 θ * turn r 2 θ = 1 := by
  have he : direction r (step 0) + direction r (step 1) + direction r (step 2) = 0 := by
    cases r <;> decide
  rw [turn, turn, turn, ← mode_add, ← mode_add, he, mode_zero]

theorem strict_mode (p : Cell) (r : Order3) (θ : Angle) :
    mode (bandFreq r p) θ = turn r 0 θ ^ (p.1+1) * (turn r 2 θ)⁻¹ ^ (p.2+1) := by
  have he : bandFreq r p =
      (p.1+1) • direction r (step 0) + (p.2+1) • (-direction r (step 2)) := by
    cases r <;> ext <;> simp [bandFreq, strictFreq, direction, step, freq] <;> ring
  rw [he, mode_add, mode_multiple, mode_multiple, mode_neg]
  rfl

theorem unit_response :
    ∀ᶠ s : ℝ × Angle in 𝓝 (0,0), s.1 ∈ Set.Icc (0:ℝ) (1/2) →
    let t := ((1/2 - s.1 : ℝ) : ℂ)
    Response t (symbol t (X s.2) (Y s.2) (Z s.2))
      (wave t (X s.2) (Y s.2) (Z s.2)) (residual t (X s.2) (Y s.2) (Z s.2)) := by
  have ht : Tendsto (fun s : ℝ × Angle => ((1/2 - s.1 : ℝ) : ℂ)) (𝓝 (0,0)) (𝓝 (1/2)) := by
    simpa using (show Continuous (fun s : ℝ × Angle => ((1/2 - s.1 : ℝ) : ℂ)) by
      fun_prop).tendsto (0,0)
  have hp (i : Fin 3) := (turn_tendsto .xyz i).comp
    (continuous_snd.tendsto ((0,0) : ℝ × Angle))
  filter_upwards [eventually_waves ht (hp 0) (hp 1) (hp 2)] with s hs
  intro h
  have hb (i : Fin 3) : ‖((1/2 - s.1 : ℝ) : ℂ) * turn .xyz i s.2‖ ≤ 1/2 := by
    rw [norm_mul, turn_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
    exact sub_le_self _ h.1
  exact hs (turn_product .xyz _) (hb 0) (hb 1) (hb 2)

end
end YoungRuns1a
