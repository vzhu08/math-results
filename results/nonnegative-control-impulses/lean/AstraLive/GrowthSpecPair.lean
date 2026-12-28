import AstraLive.GrowthBase

noncomputable section
namespace NonnegativeControl.GrowthSpec
open Matrix OscMatrix

variable {n : ℕ}

lemma lift_transpose (A : Sq n ℝ) : liftM Aᵀ = (liftM A)ᵀ := by
  ext i j
  rfl

lemma left_vector {A : Sq n ℝ} {z : ℂ} (hz : eigen A z) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (liftM A)ᵀ.mulVec v = z • v := by
  have hr := (root_iff A z).mpr hz
  rw [← Matrix.charpoly_transpose, ← lift_transpose] at hr
  obtain ⟨v,hv,he⟩ := (root_iff Aᵀ z).mp hr
  refine ⟨v,hv,?_⟩
  rw [← lift_transpose]
  exact funext he

def pairing (v : Fin n → ℂ) : (Fin n → ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun x => v ⬝ᵥ liftV x
    map_add' := by
      intro x y
      have he : liftV (x+y) = liftV x + liftV y := by
        funext i
        simp [liftV]
      rw [he, dotProduct_add]
    map_smul' := by
      intro c x
      have he : liftV (c • x) = c • liftV x := by
        funext i
        simp [liftV, Complex.real_smul]
      rw [he, dotProduct_smul]
      rfl
  } : (Fin n → ℝ) →ₗ[ℝ] ℂ)

lemma paired {A : Sq n ℝ} {v : Fin n → ℂ} {z : ℂ}
    (hv : (liftM A)ᵀ.mulVec v = z • v) (x : Fin n → ℝ) :
    pairing v (A.mulVec x) = z * pairing v x := by
  have he : liftV (A.mulVec x) = (liftM A).mulVec (liftV x) :=
    funext (Complex.ofRealHom.map_mulVec A x)
  change v ⬝ᵥ liftV (A.mulVec x) = z * (v ⬝ᵥ liftV x)
  rw [he, dotProduct_mulVec, ← Matrix.mulVec_transpose, hv, smul_dotProduct, smul_eq_mul]

lemma eflow_transpose (A : Sq n ℝ) (t : ℝ) : (eflow A t)ᵀ = eflow Aᵀ t := by
  ext i j
  simp only [Matrix.transpose_apply, eflow, Matrix.of_apply, ← Matrix.transpose_pow]

lemma paired_ray {A : Sq n ℝ} {v : Fin n → ℂ} {z : ℂ}
    (hv : (liftM A)ᵀ.mulVec v = z • v) (t : ℝ) (x : Fin n → ℝ) :
    pairing v (ray A x t) = Complex.exp (t * z) * pairing v x := by
  apply paired
  rw [← lift_transpose, eflow_transpose, liftM_exp]
  apply exp_eigen
  rw [Matrix.smul_mulVec, lift_transpose, hv, smul_smul]

lemma pairing_ne (hn : 0 < n) {A : Sq n ℝ} {B : Fin n → ℝ} (hb : cyclicCol A B)
    {v : Fin n → ℂ} (hne : v ≠ 0) {z : ℂ} (hv : (liftM A)ᵀ.mulVec v = z • v) :
    pairing v B ≠ 0 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro h0
  have hz (j : ℕ) : pairing v ((A^j).mulVec B) = 0 := by
    induction j with
    | zero => simpa using h0
    | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, paired hv, ih, mul_zero]
  unfold cyclicCol at hb
  have top := hb.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi])
  have hsub : Submodule.span ℝ (Set.range (fun j : Fin n => (A ^ j.val).mulVec B)) ≤
      LinearMap.ker (pairing v).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hz j.val
  rw [top] at hsub
  apply hne
  funext i
  have h : v ⬝ᵥ liftV (Pi.single i 1) = 0 := hsub Submodule.mem_top
  have he : liftV (Pi.single i 1) = Pi.single i 1 := by
    funext j
    simp [liftV, Pi.single_apply]
  rw [he, dotProduct_single_one] at h
  exact h

lemma normalized (hn : 0 < n) {A : Sq n ℝ} {B : Fin n → ℝ} (hb : cyclicCol A B)
    {z : ℂ} (hz : eigen A z) :
    ∃ p : (Fin n → ℝ) →L[ℝ] ℂ, p B = 1 ∧
      ∀ t x, p (ray A x t) = Complex.exp (t*z) * p x := by
  obtain ⟨v,hne,hv⟩ := left_vector hz
  have hnz := pairing_ne hn hb hne hv
  refine ⟨(pairing v B)⁻¹ • pairing v, ?_, ?_⟩
  · rw [_root_.smul_apply, smul_eq_mul, inv_mul_cancel₀ hnz]
  · intro t x
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      paired_ray hv, mul_left_comm]

end NonnegativeControl.GrowthSpec
