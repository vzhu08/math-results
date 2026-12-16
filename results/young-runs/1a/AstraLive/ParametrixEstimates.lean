import AstraLive.InverseObstruction

/-! It suffices to estimate the defect of approximate solutions K(s)y in
unweighted norm and their scalar pairings. The inverse may grow like 1/s. -/
noncomputable section
namespace YoungRuns

open Filter Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def InvGrowth (U : ℝ → E →L[ℂ] E) : Prop :=
  ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), s * ‖U s‖ ≤ C

def pairInverse (U : ℝ → E →L[ℂ] E) (embed : V →ₗ[ℂ] E) (test : V → E →L[ℂ] ℂ)
    (s : ℝ) (x : V) : V →ₗ[ℂ] ℂ :=
  (test x).toLinearMap.comp ((U s).toLinearMap.comp embed)

variable {U : ℝ → E →L[ℂ] E}

theorem InvGrowth.apply_error (hu : InvGrowth U) (w : E →L[ℂ] ℂ) {v : ℝ → E}
    (n : ℕ) (hv : Tendsto (fun s => ‖v s‖ / s^(n+1)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    atOrder n (fun s => w (U s (v s))) := by
  obtain ⟨C, hC⟩ := hu
  have hl := (tendsto_const_nhds (x := ‖w‖ * C)).mul hv
  rw [mul_zero] at hl
  unfold atOrder
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hC, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hc hs
  have hp : 0 < s := hs
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le]
  calc
    _ ≤ ‖w‖ * (‖U s‖ * ‖v s‖) / s^n := by
      gcongr
      exact (w.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((U s).le_opNorm _) (norm_nonneg _))
    _ = ‖w‖ * (s * ‖U s‖) * (‖v s‖ / s^(n+1)) := by rw [pow_succ]; field_simp
    _ ≤ _ := by gcongr

theorem InvGrowth.log_growth (hu : InvGrowth U) (w : E →L[ℂ] ℂ) (y : E) :
    LogSmall 0 (fun s => (s : ℂ)^2 * w (U s y)) := by
  intro p
  have hv : Tendsto (fun s : ℝ => ‖(((s : ℂ)^2 * p.eval (logValue s)) • y)‖ / s^(0+1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hp := (x_mul_log_poly_zero p).norm.mul (tendsto_const_nhds (x := ‖y‖))
    rw [norm_zero, zero_mul] at hp
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    have hs' : 0 < s := hs
    simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs'.le,
      logValue, pow_one, Nat.zero_add]
    field_simp
  have h := hu.apply_error w (v := fun s => ((s : ℂ)^2 * p.eval (logValue s)) • y) 0 hv
  unfold atOrder at *
  apply h.congr
  intro s
  simp only [map_smul, smul_eq_mul]
  ring

namespace Correction

variable (D : Correction V) (embed : V →ₗ[ℂ] E)

/-- Truncate the normalized correction at order n+1. -/
def vectorTrunc (y : V) (n : ℕ) (s : ℝ) : E :=
  embed y + ∑ i ∈ Finset.range (n+1), (s : ℂ)^(i+1) •
    (embed (D.A (i+1) y) + logValue s • embed (D.B (i+1) y))

/-- K is normalized by composing with the constant inverse of T. This
statement asks only for a scalar expansion of K and a vector estimate on LK. -/
structure Approximation (test : V → E →L[ℂ] ℂ) (L : ℝ → E →L[ℂ] E) (K : ℝ → V → E) :
    Prop where
  paired : ∀ x y, HasLogExpansion (fun s => test x (K s y)) (fun n => D.K n x y)
  defect : ∀ y n, Tendsto (fun s => ‖D.vectorTrunc embed y n s - L s (K s y)‖ / s^(n+1))
    (𝓝[>] (0 : ℝ)) (𝓝 0)

variable {D embed} {test : V → E →L[ℂ] ℂ} {L : ℝ → E →L[ℂ] E} {K : ℝ → V → E}

theorem Approximation.estimates (h : D.Approximation embed test L K) (hu : InvGrowth U)
    (hinv : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, U s (L s z) = z) :
    D.Estimates (pairInverse U embed test) := by
  refine ⟨fun x y n => ?_, fun x y => hu.log_growth (test x) (embed y)⟩
  have h₁ := hu.apply_error (test x)
    (v := fun s => D.vectorTrunc embed y n s - L s (K s y)) n (h.defect y n)
  have h₂ : atOrder n (fun s => test x (K s y) - D.kTrunc x y n s) := h.paired x y n
  have hr := h₁.add h₂
  rw [add_zero] at hr
  unfold atOrder
  apply hr.congr'
  filter_upwards [hinv] with s hs
  rw [← add_div]
  congr 1
  simp only [map_sub, hs, vectorTrunc, map_add, map_sum, map_smul, smul_eq_mul, residual,
    summand, pairInverse, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  ring

end Correction
end YoungRuns
