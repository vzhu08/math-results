import AstraLive.HNormalizer
import AstraLive.PeerThrough

/- H specialization of Through. -/
namespace YoungRuns1b
open YoungRuns1a
open MeasureTheory
open scoped Classical
noncomputable section

variable {φ : Columns} {g : Angle → ℂ} {t : ℂ} {C : ℝ}

theorem through_row (ht : ‖t‖ ≤ 1/2) (hp : ∀ p, Continuous (φ p))
    (hb : ∀ p θ, ‖φ p θ‖ ≤ C) (hg : Continuous g) (i j : ℕ) :
    fieldAction t (fun k l => coeffIntegral φ g (k,l)) i j =
      ∫ θ, fieldAction t (fieldAt φ θ) i j * g θ ∂torus := by
  let f (n : ℕ) (θ : Angle) := jumpTerm t n * φ (i+(n+1),j) θ
  have hc (n : ℕ) : Continuous (f n) := continuous_const.mul (hp _)
  have hs := (YoungRuns.jump_summable ht).norm.mul_right C
  have hd (n : ℕ) (θ : Angle) : ‖f n θ‖ ≤ ‖jumpTerm t n‖ * C := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ θ) (norm_nonneg _)
  have he := (integrate_series hc hs hd hg).tsum_eq
  simp only [f,mul_assoc,integral_const_mul] at he
  have h₀ := integrable_torus ((continuous_tsum hc hs hd).mul hg)
  have h₁ (n : ℕ) := integrable_torus ((continuous_const (y := jumpTerm t n)).mul
    ((hp (i-(n+1),j+(n+1))).mul hg))
  have h₂ (n : ℕ) := integrable_torus ((continuous_const (y := jumpTerm t n)).mul
    ((hp (i,j-(n+1))).mul hg))
  have h₃ := integrable_finsetSum (Finset.range i) (fun n _ => h₁ n)
  have h₄ := integrable_finsetSum (Finset.range j) (fun n _ => h₂ n)
  simp only [fieldAction,fieldAt,coeffIntegral,sub_mul,add_mul,Finset.sum_mul,mul_assoc]
  erw [integral_sub (integrable_torus ((hp (i,j)).mul hg)) ((h₀.add h₃).add h₄),
    integral_add (h₀.add h₃) h₄,integral_add h₀ h₃, integral_finsetSum _ (fun n _ => h₁ n),
    integral_finsetSum _ (fun n _ => h₂ n),he]
  simp only [integral_const_mul,f,Pi.mul_apply]

theorem off_kernel (ht : ‖t‖ ≤ 1/2) (u : Lattice) {x : Point} (hx : ¬ Quadrant x) :
    (L t u).val x = u.val x := by
  have he (i : Fin 3) : (oddRunWeight (YoungRuns.weightedStep t i) u).val x = 0 := by
    rw [← (run_entry ht u x i).tsum_eq]
    simp [YoungRuns.translate_apply, show ¬ YoungRuns.Quadrant x from hx]
  simp only [L,kernelH,oddWalkKernel,sub_apply,one_apply_eq_self,sum_apply,lp.coeFn_sub,Pi.sub_apply,
    lp.coeFn_sum,Finset.sum_apply,he,Finset.sum_const_zero,sub_zero]

theorem through_kernel (ht : ‖t‖ ≤ 1/2) (hp : ∀ p, Continuous (φ p))
    (hb : ∀ p θ, ‖φ p θ‖ ≤ C) (hg : Continuous g) {u : Lattice}
    (hu : ∀ x, u.val x = fill (coeffIntegral φ g) x) (x : Point) :
    (L t u).val x = fill (fun p => ∫ θ,
      fieldAction t (fieldAt φ θ) p.1 p.2 * g θ ∂torus) x := by
  by_cases hx : Quadrant x
  · rw [← lift_lower hx,fill_lift]
    have hr : restrictQ u = fun i j => coeffIntegral φ g (i,j) := by
      funext i j
      change u.val (liftCell (i,j)) = _
      rw [hu,fill_lift]
    change restrictQ (L t u) _ _ = _
    rw [L,YoungRuns.fieldAction_restrictQ ht,hr,through_row ht hp hb hg]
  · rw [off_kernel ht _ hx,hu]
    simp [fill,hx]

end
end YoungRuns1b
