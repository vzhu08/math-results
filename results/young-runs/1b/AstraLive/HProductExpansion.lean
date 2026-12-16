import AstraLive.HRegularWave
import AstraLive.HSmoothKernel
import AstraLive.HDefectExpansion

/- H specialization of ProductExpansion. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter Set MeasureTheory
open YoungRuns (SingleExpansion)
open scoped Topology ContDiff Classical
noncomputable section

variable {a ρ s : ℝ}

def basePart (H : Factors a) (s : ℝ) (y : rapidSpace) :=
  (scaleM a : ℂ) • L (radialT s) y.val + waveSum H 0 s y

theorem regular_basePart (H : Factors a) (ha : Box a) (y : rapidSpace) :
    RegularPart (fun s => basePart H s y) :=
  ((regular_kernel y.property).scale _).add (waveSum_regular H ha y)

def fullProduct (H : Factors a) (s : ℝ) (y : rapidSpace) :=
  basePart H s y + H.defect s y

theorem full_coord (H : Factors a) (h : Disk ρ a) (ha : Box a) (hs : ‖s‖ < a)
    (ht : s ∈ Icc 0 criticalH) (y : rapidSpace) (x : Point) :
    (fullProduct H s y).val x =
      ((scaleM a : ℂ) • L (radialT s) y.val : Lattice).val x +
        fill (coeffIntegral (correctionColumn a s) (signal y.val)) x := by
  rw [fullProduct,basePart,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,
    H.defect_coord h hs.le ht,waveSum_coord H ha hs,add_assoc]
  have hi := ha.admissible hs.le
  apply congrArg (fun z => ((scaleM a : ℂ) • L (radialT s) y.val : Lattice).val x + z)
  simp only [fill,coeffIntegral,correctionColumn,Pi.add_apply,add_mul]
  split
  · exact (integral_add (integrable_torus ((localWave_continuous hi.1 hi.2 _).mul
      (signal_continuous y.property))) (integrable_torus (H.defect_continuous h hs.le ht y _))).symm
  · exact zero_add _

theorem full_critical (H : Factors a) (N : Normalizer a) (h : Disk ρ a) (ha : Box a)
    (ht : Tiny (residualColumns a 0)) (y : rapidSpace) :
    fullProduct H 0 y = (N.Q y).val := by
  have hh : ‖(0:ℝ)‖ < a := by rw [norm_zero]; exact h.pos
  apply lp.ext
  funext x
  rw [full_coord H h ha hh ⟨le_rfl, criticalH_positive.le⟩,N.product (ha.admissible hh.le) ht]
  simp [radialT]

theorem full_actual (H : Factors a) (h : Disk ρ a) (ha : Box a) (hi : InteriorGerm a)
    (y : rapidSpace) :
    (fun s => fullProduct H s y) =ᶠ[𝓝[>] (0:ℝ)]
      fun s => L (radialT s) (candidate a s y) := by
  filter_upwards [hi,Ioo_mem_nhdsGT h.pos] with s hs ht
  have hh : ‖s‖ < a := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
  apply lp.ext
  funext x
  rw [full_coord H h ha hh ⟨ht.1.le,hs.1.half⟩,candidate_product hs.1]

theorem product_expansion (H : Factors a) (N : Normalizer a) (h : Disk ρ a) (ha : Box a)
    (ht : Tiny (residualColumns a 0)) (hi : InteriorGerm a) (y : rapidSpace) :
    ∃ A B : ℕ → rapidSpace,
      SingleExpansion (fun s => L (radialT s) (candidate a s y))
        (fun i => (A i).val) (fun i => (B i).val) ∧
      A 0 = N.Q y ∧ (∀ i, i < 3 → B i = 0) ∧
      (B 3).val = ((logConstant ρ : ℂ) * H.right y 0) • damp (H.tail 0) := by
  obtain ⟨A,he,h₀⟩ := (regular_basePart H ha y).expansion
  obtain ⟨C,B,hc,hl,hb,hc₀⟩ := H.defect_expansion h y
  refine ⟨fun n => A n + C n,B,?_,Subtype.ext ?_,hl,hb⟩
  · have hh := (he.add hc).congr (full_actual H h ha hi y)
    simpa only [Pi.zero_apply,zero_add,Submodule.coe_add] using hh
  · rw [Submodule.coe_add,h₀,hc₀]
    exact full_critical H N h ha ht y

end
end YoungRuns1b
