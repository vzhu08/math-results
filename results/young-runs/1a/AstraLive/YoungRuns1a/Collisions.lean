import AstraLive.YoungRuns1a.Angles

namespace YoungRuns1a
noncomputable section

theorem ampC_flip (t x y : ℂ) : ampC t y x = -ampC t x y := by
  rw [ampC,ampC,outer_swap t x y,waveC_swap]

theorem ampC_refl (t x : ℂ) : ampC t x x = 0 := by simp [ampC,waveC]

def Collision (x y z : ℂ) := x = y ∨ y = z ∨ z = x

theorem cyclic_collision (t : ℂ) (F : ℂ → ℂ → ℂ → FieldQ)
    (h : ∀ x y, F x x y + F x y x + F y x x = 0)
    {x y z : ℂ} (he : Collision x y z) :
    waveScale t • (F x y z + F y z x + F z x y) = 0 := by
  suffices F x y z + F y z x + F z x y = 0 by rw [this,smul_zero]
  rcases he with rfl|rfl|rfl
  · exact h _ _
  · rw [add_assoc,add_comm]
    exact h _ _
  · rw [add_comm,← add_assoc]
    exact h _ _

theorem wave_collision (t : ℂ) {x y z : ℂ} (he : Collision x y z) :
    wave t x y z = 0 := by
  apply cyclic_collision t (packet t) _ he
  intro u v
  funext i j
  simp only [packet, Pi.smul_apply, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    amplitudeI, amplitudeJ, ampC_refl, ampC_flip t u v, inner_swap t u v, outer_swap t u v]
  ring

theorem residual_collision (t : ℂ) {x y z : ℂ} (he : Collision x y z) :
    residual t x y z = 0 := by
  apply cyclic_collision t (remnant t) _ he
  intro u v
  funext i j
  simp only [remnant, Pi.smul_apply, Pi.zero_apply, Pi.add_apply, smul_eq_mul,
    amplitudeI, amplitudeJ, ampC_refl, ampC_flip t u v, inner_swap t u v, outer_swap t u v]
  ring

theorem alternant_collision (p : Cell) (θ : Angle) (he : Collision (X θ) (Y θ) (Z θ)) :
    alternant p θ = 0 := by
  let f (x z : ℂ) := x ^ (p.1+1) * z⁻¹ ^ (p.2+1)
  have hm (r : Order3) : mode (strictFreq p r) θ = f (turn r 0 θ) (turn r 2 θ) :=
    strict_mode p r θ
  simp only [alternant, sum_order3, sign3, hm,one_mul,neg_mul]
  change f (X θ) (Z θ) + (f (Y θ) (X θ) + (f (Z θ) (Y θ) +
    (-f (Y θ) (Z θ) + (-f (X θ) (Y θ) + -f (Z θ) (X θ))))) = 0
  rcases he with h|h|h <;> rw [h] <;> ring

theorem X_formula (a b : ℝ) : X (a,b) = phase 1 a := by
  simp [X,turn,direction,step,freq,mode,phase]

theorem Z_formula (a b : ℝ) : Z (a,b) = phase 1 b := by
  simp [Z,turn,direction,step,freq,mode,phase]

theorem Y_formula (a b : ℝ) : Y (a,b) = phase 1 (-a-b) := by
  simp [Y,turn,direction,step,freq,mode,phase,← Complex.exp_add]
  congr 1
  ring

theorem wall_first (a : ℝ) : Collision (X (a,1*a)) (Y (a,1*a)) (Z (a,1*a)) :=
  Or.inr (Or.inr (by rw [X_formula,Z_formula,one_mul]))

theorem wall_second (a : ℝ) : Collision (X (a,-2*a)) (Y (a,-2*a)) (Z (a,-2*a)) :=
  Or.inl (by rw [X_formula,Y_formula,show -a- -2*a = a by ring])

theorem wall_third (a : ℝ) : Collision (X (a,-1/2*a)) (Y (a,-1/2*a)) (Z (a,-1/2*a)) :=
  Or.inr (Or.inl (by rw [Y_formula,Z_formula,show -a- -1/2*a = -1/2*a by ring]))

end
end YoungRuns1a
