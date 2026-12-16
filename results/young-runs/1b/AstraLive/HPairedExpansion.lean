import AstraLive.HFactors
import AstraLive.HSingularChart

/- H specialization of PairedExpansion. -/
namespace YoungRuns1b
open YoungRuns1a
open Set Filter MeasureTheory
open YoungRuns (SingleExpansion)
open scoped Topology ContDiff
noncomputable section

variable {a ρ s : ℝ}

def Factors.paired (H : Factors a) (x y : rapidSpace) (q : Local) :=
  H.left x q * H.right y q

theorem Factors.paired_smooth (H : Factors a) (x y : rapidSpace) :
    ContDiff ℝ ∞ (H.paired x y) := (H.sl x).mul (H.sr y)

theorem Factors.paired_eq (H : Factors a) (h : Interior a s) (hs : ‖s‖ ≤ a)
    (x y : rapidSpace) : test x.val (candidate a s y) =
    (scaleM a : ℂ) * test x.val y.val + singular a (H.paired x y) s := by
  rw [candidate_pairing h,singular]
  apply congrArg ((scaleM a : ℂ) * test x.val y.val + ·)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  dsimp only
  rcases le_total ‖θ‖ (2*a) with hθ | hθ
  · rw [H.hl s hs θ hθ,H.hr s hs θ hθ,singularWeight,paired,smul_eq_mul]
    ring
  · rw [weight_outer h.ok.1 _ hθ,cutoff_outer h.ok.1 hθ]
    simp

def InteriorGerm (a : ℝ) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), Interior a s ∧ ‖s‖ ≤ a

theorem germ_small : ∀ᶠ a in 𝓝[>] (0:ℝ), InteriorGerm a := by
  filter_upwards [interior_small,self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha hp
  filter_upwards [ha,Ioo_mem_nhdsGT (show 0 < a from hp)] with s hs ht
  exact ⟨hs,by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2.le⟩

theorem Factors.expansion (H : Factors a) (h : Disk ρ a) (hi : InteriorGerm a)
    (x y : rapidSpace) :
    ∃ A B, SingleExpansion (fun s => test x.val (candidate a s y)) A B ∧
      (∀ i, i < 3 → B i = 0) ∧
      B 3 = (logConstant ρ : ℂ) * (H.left x 0 * H.right y 0) := by
  let g (_ : ℝ) := (scaleM a : ℂ) * test x.val y.val
  let U (s : ℝ) := g s + singular a (H.paired x y) s
  have he : U =ᶠ[𝓝[>] (0:ℝ)] fun s => test x.val (candidate a s y) :=
    hi.mono fun _ hs => (H.paired_eq hs.1 hs.2 x y).symm
  obtain ⟨A,B,h₁,h₂,h₃,_⟩ := h.expansion (U := U) (g := g) (H.paired_smooth x y)
    contDiff_const (Eventually.of_forall fun _ => rfl)
  exact ⟨A,B,h₁.congr he,h₂,h₃.trans (by rw [← Complex.coe_smul]; rfl)⟩

/-- The actual unnormalized parametrix has a single-log expansion at
every order in every rapid pairing. The first possible log factors
through the two independent wall quotients at the origin. -/
theorem paired_expansion :
    ∃ ρ : ℝ, 0 < logConstant ρ ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ H : Factors a,
      ∀ x y : rapidSpace, ∃ A B, SingleExpansion (fun s => test x.val (candidate a s y)) A B ∧
        (∀ i, i < 3 → B i = 0) ∧
        B 3 = (logConstant ρ : ℂ) * (H.left x 0 * H.right y 0) := by
  obtain ⟨ρ,hd⟩ := disk_small
  obtain ⟨_,h⟩ := hd.exists
  refine ⟨ρ,logConstant_pos h.radius,?_⟩
  filter_upwards [hd,germ_small,factors_small] with a ha hi hH
  obtain ⟨H⟩ := hH
  exact ⟨H,H.expansion ha hi⟩

end
end YoungRuns1b
