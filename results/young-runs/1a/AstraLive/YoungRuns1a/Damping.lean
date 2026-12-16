import AstraLive.YoungRuns1a.PairedExpansion

namespace YoungRuns1a
open Filter Set YoungRuns MeasureTheory
open scoped Topology ContDiff Classical
noncomputable section

def dampAt (x : Point) :=
  if Quadrant x then (3/4:ℂ)^(x.1.toNat+x.2.toNat) else 0

theorem dampAt_norm (x : Point) : ‖dampAt x‖ ≤ 1 := by
  unfold dampAt
  split
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  · simp

theorem damp_point (u : Lattice) (x : Point) : ‖dampAt x * u.val x‖ ≤ ‖u.val x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (dampAt_norm x))

def dampLinear : Lattice →ₗ[ℂ] Lattice where
  toFun u := ⟨fun x => dampAt x * u.val x, u.property.norm.mono (damp_point u)⟩
  map_add' u v := lp.ext (funext fun x => mul_add (dampAt x) (u.val x) (v.val x))
  map_smul' c u := lp.ext (funext fun x => mul_left_comm (dampAt x) c (u.val x))

def damp : Operator :=
  dampLinear.mkContinuous 1 fun u => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (damp_point u)

theorem damp_apply (u : Lattice) (x : Point) : (damp u).val x = dampAt x * u.val x := rfl

theorem damp_off (u : Lattice) {x : Point} (hx : ¬ Quadrant x) : (damp u).val x = 0 := by
  simp [damp_apply,dampAt,hx]

theorem damp_coord (u : Lattice) (p : Cell) :
    (damp u).val (liftCell p) = (3/4:ℂ)^(p.1+p.2) * u.val (liftCell p) := by
  simp [damp_apply,dampAt,liftCell,Quadrant]

theorem damp_rapid (u : Lattice) : Rapid (damp u) := by
  apply rapid_of_moments
  intro m
  have hs : Summable (fun p => radius (liftCell p)^m * ‖(damp u).val (liftCell p)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (radius_pos _).le _)
      (norm_nonneg _)) ?_ ((geometric_cells m).mul_right ‖u‖)
    intro p
    rw [damp_coord,norm_mul,norm_pow,show ‖(3/4:ℂ)‖ = 3/4 by norm_num,
      radius_lift,← mul_assoc]
    apply mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) _ _)
    unfold size
    positivity
  have he (x : Point) (hx : x ∉ Set.range liftCell) :
      radius x ^ m * ‖(damp u).val x‖ = 0 := by
    rw [damp_off _ (fun hh => hx ⟨_,lift_lower hh⟩),norm_zero,mul_zero]
  exact ((lift_injective.hasSum_iff (f := fun x => radius x^m * ‖(damp u).val x‖) he).mp
    hs.hasSum).summable

variable {a s ρ : ℝ}

theorem Disk.eval_map {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {F : Local → E} (h : Disk ρ a) (hs : s ∈ Icc 0 (1/2))
    (hf : Continuous F) (T : E →L[ℂ] ℂ) :
    T (singular a F s) = ∫ θ, singularWeight a s θ * T (F (s,θ)) ∂torus := by
  have hc : Continuous (fun θ => singularWeight a s θ • F (s,θ)) := by
    have hw := h.weight hs
    fun_prop
  rw [singular,← T.integral_comp_comm (integrable_torus hc)]
  simp only [map_smul,smul_eq_mul]

variable {F : Local → Lattice}

theorem Disk.eval (h : Disk ρ a) (hs : s ∈ Icc 0 (1/2)) (hf : Continuous F) (x : Point) :
    (singular a F s).val x =
      ∫ θ, singularWeight a s θ * (F (s,θ)).val x ∂torus := by
  exact h.eval_map hs hf (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x)

end
end YoungRuns1a
