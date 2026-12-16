import AstraLive.HPairedExpansion
import AstraLive.PeerDamping

/- H specialization of DefectExpansion. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set MeasureTheory
open YoungRuns (SingleExpansion)
open scoped Topology ContDiff Classical
noncomputable section

variable {a s ρ : ℝ}

theorem Disk.eval_map {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {F : Local → E} (h : Disk ρ a) (hs : s ∈ Icc 0 criticalH)
    (hf : Continuous F) (T : E →L[ℂ] ℂ) :
    T (singular a F s) = ∫ θ, singularWeight a s θ * T (F (s,θ)) ∂torus := by
  have hc : Continuous (fun θ => singularWeight a s θ • F (s,θ)) := by
    have hw := h.weight hs
    fun_prop
  rw [singular,← T.integral_comp_comm (integrable_torus hc)]
  simp only [map_smul,smul_eq_mul]

variable {F : Local → Lattice}

theorem Disk.eval (h : Disk ρ a) (hs : s ∈ Icc 0 criticalH) (hf : Continuous F) (x : Point) :
    (singular a F s).val x =
      ∫ θ, singularWeight a s θ * (F (s,θ)).val x ∂torus := by
  exact h.eval_map hs hf (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x)

namespace Factors
variable (H : Factors a)

def tailWave (y : rapidSpace) (q : Local) := H.right y q • H.tail q

theorem tailWave_smooth (y : rapidSpace) : ContDiff ℝ ∞ (H.tailWave y) :=
  (H.sr y).smul H.st

def defect (s : ℝ) (y : rapidSpace) := damp (singular a (H.tailWave y) s)

theorem defect_term (ha : 0 < a) (hs : ‖s‖ ≤ a) (y : rapidSpace) (p : Cell) (θ : Angle) :
    (3/4:ℂ)^(p.1+p.2) * (singularWeight a s θ * (H.tailWave y (s,θ)).val (liftCell p)) =
    residualColumns a s p θ * signal y.val θ := by
  rcases le_total ‖θ‖ (2*a) with hθ|hθ
  · have he := (H.ht s hs θ hθ).coord p
    simp only [lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,pow_zero,one_mul,tilt] at he
    have hh : (3/4:ℂ)^(p.1+p.2) * ((vand θ : ℂ) * (H.tail (s,θ)).val (liftCell p)) =
        residue (s,θ) p.1 p.2 := by
      rw [he,← mul_assoc,← mul_pow]
      norm_num
    rw [H.hr s hs θ hθ,residualColumns,← hh]
    simp only [singularWeight,tailWave,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    ring
  · simp [weight_outer ha s hθ,residualColumns,cutoff_outer ha hθ]

theorem defect_coord (h : Disk ρ a) (hs : ‖s‖ ≤ a) (ht : s ∈ Icc 0 criticalH)
    (y : rapidSpace) (x : Point) :
    (H.defect s y).val x =
      fill (coeffIntegral (residualColumns a s) (signal y.val)) x := by
  by_cases hx : Quadrant x
  · rw [← lift_lower hx,defect,damp_coord,h.eval ht (H.tailWave_smooth y).continuous,
      ← integral_const_mul,fill_lift,coeffIntegral]
    exact integral_congr_ae (Eventually.of_forall (H.defect_term h.pos hs y _))
  · rw [defect,damp_off _ hx,fill,ite_eq_right hx]

include H in
theorem defect_continuous (h : Disk ρ a) (hs : ‖s‖ ≤ a) (ht : s ∈ Icc 0 criticalH)
    (y : rapidSpace) (p : Cell) :
    Continuous (fun θ => residualColumns a s p θ * signal y.val θ) := by
  simp only [← H.defect_term h.pos hs]
  have hc := (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 (liftCell p)).continuous.comp
    ((H.tailWave_smooth y).continuous.comp ((continuous_const (y := s)).prodMk (continuous_id (X := Angle))))
  exact continuous_const.mul ((h.weight ht).mul hc)

theorem defect_expansion (h : Disk ρ a) (y : rapidSpace) :
    ∃ A B : ℕ → rapidSpace,
      SingleExpansion (fun s => H.defect s y) (fun i => (A i).val) (fun i => (B i).val) ∧
      (∀ i, i < 3 → B i = 0) ∧
      (B 3).val = ((logConstant ρ : ℂ) * H.right y 0) • damp (H.tail 0) ∧
      (A 0).val = H.defect 0 y := by
  let U := singular a (H.tailWave y)
  obtain ⟨A,B,h₁,h₂,h₃,h₄⟩ := h.expansion (U := U) (g := fun _ => 0)
    (H.tailWave_smooth y) contDiff_const (Eventually.of_forall fun _ => (zero_add _).symm)
  refine ⟨fun i => ⟨damp (A i),damp_rapid _⟩,fun i => ⟨damp (B i),damp_rapid _⟩,
    h₁.map damp,fun i hi => Subtype.ext ?_,?_,congrArg damp h₄⟩
  · exact (congrArg damp (h₂ i hi)).trans (map_zero damp)
  · change damp (B 3) = _
    rw [h₃,← Complex.coe_smul,tailWave,← mul_smul,map_smul]

end Factors
end
end YoungRuns1b
