import AstraLive.OscMatrixSpectrum

noncomputable section
namespace NonnegativeControl.OscMatrix
open scoped Matrix.Norms.Operator
open Matrix NormedSpace Polynomial

variable {n : ℕ}

theorem exp_eigen {M : Sq n ℂ} {v : Fin n → ℂ} {z : ℂ}
    (h : M.mulVec v = z • v) : (exp M).mulVec v = Complex.exp z • v := by
  have pow (i : ℕ) : (M^i).mulVec v = z^i • v := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have lhs := (exp_series_hasSum_exp' (𝕂 := ℂ) M).mapL (actL v)
  have rhs := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  refine lhs.unique (rhs.congr_fun ?_)
  intro i
  change ((i.factorial : ℂ)⁻¹ • M^i).mulVec v = ((i.factorial : ℂ)⁻¹ • z^i) • v
  rw [Matrix.smul_mulVec, pow, smul_eq_mul, smul_smul]

lemma exp_comm (M : Sq n ℂ) (Q : Polynomial ℂ) (δ : ℂ) :
    Commute (aeval M Q) (exp (δ • M)) := by
  have hc := (Commute.all Q X).map (aeval M)
  rw [aeval_X] at hc
  exact (hc.smul_right δ).exp_right

lemma tail_kill {M : Sq n ℂ} {x : Fin n → ℂ} {Q : Polynomial ℂ} {z : ℂ}
    (h : (aeval M ((X - C z) * Q)).mulVec x = 0) (δ : ℂ) :
    (aeval M Q).mulVec ((exp (δ • M)).mulVec x - Complex.exp (δ*z) • x) = 0 := by
  have he : M.mulVec ((aeval M Q).mulVec x) = z • (aeval M Q).mulVec x := by
    rw [aeval_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at h
    exact h
  have hd : (δ • M).mulVec ((aeval M Q).mulVec x) = (δ * z) • (aeval M Q).mulVec x := by
    rw [Matrix.smul_mulVec, he, smul_smul]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, (exp_comm M Q δ).eq,
    ← Matrix.mulVec_mulVec, exp_eigen hd, sub_self]

lemma step_power (E : Sq n ℂ) (p : (Fin n → ℂ) →ₗ[ℂ] ℂ) (x : Fin n → ℂ) (u : ℂ) :
    stepSeq u (fun j => p ((E^j).mulVec x)) =
      (fun j => p ((E^j).mulVec (E.mulVec x - u • x))) := by
  funext j
  rw [stepSeq, pow_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    map_sub, map_smul, smul_eq_mul]

lemma annih_from_factors (M : Sq n ℂ) (δ : ℂ) (p : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (L : List ℂ) (x : Fin n → ℂ) (h : (aeval M (factors L)).mulVec x = 0) :
    annih (L.map fun z => Complex.exp (δ * z))
      (fun j => p ((exp (δ • M)^j).mulVec x)) := by
  induction L generalizing x with
  | nil =>
    have hx : x = 0 := by simpa [factors] using h
    subst x
    simp [annih]
  | cons z L ih =>
    rw [List.map_cons, annih, step_power]
    apply ih
    apply tail_kill
    simpa only [factors, List.map_cons, List.prod_cons] using h

theorem real_annih (A : Sq n ℝ) (L : List ℂ) (h : aeval (liftM A) (factors L) = 0)
    (p : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) (δ : ℝ) :
    annih (L.map fun z => Complex.exp (δ * z))
      (fun j => (p ((eflow A ((j : ℝ)*δ)).mulVec x) : ℂ)) := by
  simp_rw [lift_sequence]
  exact annih_from_factors (liftM A) δ (liftP p) L (liftV x) (by rw [h, Matrix.zero_mulVec])

end NonnegativeControl.OscMatrix
