import AstraLive.YoungRuns1a.CubicAdjustment
import AstraLive.YoungRuns1a.Criterion

namespace YoungRuns1a
open Filter Set YoungRuns
open scoped Topology
noncomputable section

/-- All analytic choices are simultaneous and do not depend on a
recurrence or the corner calculation. -/
structure Setup where
  ρ : ℝ
  a : ℝ
  H : Factors a
  N : Normalizer a
  disk : Disk ρ a
  box : Box a
  tiny : Tiny (residualColumns a 0)
  germ : InteriorGerm a

theorem setup_exists : Nonempty Setup := by
  obtain ⟨ρ,hρ⟩ := disk_small
  obtain ⟨a,ha,hb,⟨H⟩,⟨N⟩,ht,hi⟩ :=
    (hρ.and (box_small.and (factors_small.and
      (normalization.and (tiny_residual.and germ_small))))).exists
  exact ⟨ρ,a,H,N,ha,hb,ht,hi⟩

namespace Setup
variable (S : Setup)

def factor (c : ℂ) (y : rapidSpace) := ((logConstant S.ρ : ℂ) * S.H.right y 0) * c

def left (c : ℂ) (w x : rapidSpace) := c⁻¹ * S.H.left x 0 - probe x w.val

def error (c : ℂ) (w : rapidSpace) : rapidSpace :=
  ⟨c⁻¹ • damp (S.H.tail 0) - nearKernel 0 w.val,
    rapidSpace.sub_mem (rapidSpace.smul_mem _ (damp_rapid _))
      ((L_localized (radiusG_le (s := 0) (by norm_num))).maps_rapid w.property)⟩

def adjusted (c : ℂ) (w : rapidSpace) (s : ℝ) (y : rapidSpace) :=
  candidate S.a s y + cubicLog s • ((-S.factor c y) • w.val)

theorem scalar_adjust {c : ℂ} (hc : c ≠ 0) (w x y : rapidSpace) :
    ∃ A B : ℕ → ℂ,
      SingleExpansion (fun s => probe x (S.adjusted c w s y)) A B ∧
      (∀ i, i < 3 → B i = 0) ∧ B 3 = S.left c w x * S.factor c y := by
  obtain ⟨A,B,he,hl,hb⟩ := S.H.expansion S.disk S.germ x y
  let k := -S.factor c y * probe x w.val
  obtain ⟨D,hd,h₀⟩ := smooth_series (g := fun _ => k) contDiff_const
  let C := insertTerm 0 (insertTerm 0 (insertTerm 0 D))
  refine ⟨A,fun i => B i + C i,?_,?_,?_⟩
  · have hh := he.add (delayed_expansion hd)
    simp only [Pi.zero_apply,add_zero] at hh
    apply hh.congr
    apply Eventually.of_forall
    intro s
    simp only [adjusted,map_add,map_smul,smul_eq_mul]
    rfl
  · intro i hi
    simp only [hl i hi,zero_add]
    interval_cases i <;> rfl
  · change B 3 + D 0 = _
    rw [hb,h₀]
    unfold k left factor
    field_simp
    ring

theorem product_adjust {c : ℂ} (hc : c ≠ 0) (w y : rapidSpace) :
    ∃ A B : ℕ → rapidSpace,
      SingleExpansion (fun s => nearKernel s (S.adjusted c w s y))
        (fun i => (A i).val) (fun i => (B i).val) ∧
      A 0 = S.N.Q y ∧ (∀ i, i < 3 → B i = 0) ∧
      B 3 = S.factor c y • S.error c w := by
  obtain ⟨A,B,he,h₀,hl,hb⟩ := product_expansion S.H S.N S.disk S.box S.tiny S.germ y
  obtain ⟨C,hh,hc',hd⟩ := ((regular_kernel w.property).scale (-S.factor c y)).cubic
  refine ⟨A,fun i => B i + C i,?_,h₀,?_,?_⟩
  · have ht := he.add hh
    simp only [Pi.zero_apply,add_zero] at ht
    simp only [adjusted,map_add,map_smul,Submodule.coe_add]
    exact ht
  · intro i hi
    simp only [hl i hi,hc' i hi,zero_add]
  · apply Subtype.ext
    rw [Submodule.coe_add,hb,hd,Submodule.coe_smul_of_tower]
    change _ + (-S.factor c y) • nearKernel 0 w.val =
      S.factor c y • (c⁻¹ • damp (S.H.tail 0) - nearKernel 0 w.val)
    rw [smul_sub,← mul_smul,neg_smul,sub_eq_add_neg]
    simp only [factor,mul_inv_cancel_right₀ hc]

end Setup
end
end YoungRuns1a
