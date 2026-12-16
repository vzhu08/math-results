import AstraLive.YoungRuns1a.SignalPower

namespace YoungRuns1a
open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section

def Represents (φ : Columns) (T : Operator) : Prop :=
  ∀ u : Lattice, Rapid u → (T u).val = fill (coeffIntegral φ (signal u))

variable {φ : Columns} {T : Operator} {C : ℝ}

theorem Represents.apply (h : Represents φ T) {u : Lattice} (hu : Rapid u) (p : Cell) :
    (T u).val (liftCell p) = ∫ θ, φ p θ * signal u θ ∂torus := by
  rw [h u hu, fill_lift]
  rfl

theorem Represents.off (h : Represents φ T) {u : Lattice} (hu : Rapid u) {x : Point}
    (hx : ¬ Quadrant x) : (T u).val x = 0 := by rw [h u hu, fill, ite_eq_right hx]

theorem ColumnBound.operator (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) : ∃ T, Represents φ T := by
  let F : rapidSpace →ₗ[ℂ] Lattice := {
    toFun := fun u => h.output hc hp (signal_continuous u.property)
    map_add' := by
      intro u v
      apply lp.ext
      funext x
      change fill (coeffIntegral φ (signal (u.val+v.val))) x =
        fill (coeffIntegral φ (signal u.val)) x + fill (coeffIntegral φ (signal v.val)) x
      simp only [fill, coeffIntegral, signal_add u.property v.property, mul_add]
      split
      · exact integral_add (integrable_torus ((hp _).mul (signal_continuous u.property)))
          (integrable_torus ((hp _).mul (signal_continuous v.property)))
      · exact (zero_add _).symm
    map_smul' := by
      intro c u
      apply lp.ext
      funext x
      change fill (coeffIntegral φ (signal (c • u.val))) x =
        c * fill (coeffIntegral φ (signal u.val)) x
      simp only [fill, coeffIntegral, signal_scale, mul_left_comm _ c, integral_const_mul]
      split <;> simp }
  have hb (u : rapidSpace) : ‖F u‖ ≤ Real.sqrt (C*6) * ‖u‖ := by
    have he : ‖F u‖^2 ≤ C * (6 * ‖u‖^2) :=
      (h.output_norm hc hp (signal_continuous u.property)).trans
        (mul_le_mul_of_nonneg_left (power_signal u.property) hc.le)
    rw [← mul_assoc] at he
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ C*6)]
      using Real.sqrt_le_sqrt he
  let U := F.mkContinuous (Real.sqrt (C*6)) hb
  refine ⟨U.extend rapidSpace.subtypeL, fun u hu => ?_⟩
  have hi : IsUniformInducing rapidSpace.subtypeL := isometry_subtype_coe.isUniformInducing
  exact congrArg Subtype.val (U.extend_eq rapid_dense hi ⟨u,hu⟩)

theorem Represents.norm (ht : Represents φ T) (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) {u : Lattice} (hu : Rapid u) :
    ‖T u‖^2 ≤ C * (6 * ‖u‖^2) := by
  have he : T u = h.output hc hp (signal_continuous hu) := lp.ext (ht u hu)
  rw [he]
  exact (h.output_norm _ _ _).trans (mul_le_mul_of_nonneg_left (power_signal hu) hc.le)

theorem Represents.small (ht : Represents φ T) (h : ColumnBound φ (1/6))
    (hp : ∀ p, Continuous (φ p)) {u : Lattice} (hu : Rapid u) :
    ‖⟪T u,u⟫_ℂ‖ ≤ ‖u‖^2 := by
  have hle : ‖T u‖ ≤ ‖u‖ := by nlinarith [ht.norm h (by norm_num) hp hu, norm_nonneg u]
  rw [sq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end
end YoungRuns1a
