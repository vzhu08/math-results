import AstraLive.YoungRuns1a.ResidualColumns
import AstraLive.YoungRuns1a.WaveDecay

namespace YoungRuns1a
open Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

theorem torus_scalar (c : ℝ) : (∫ _ : Angle, c ∂torus) = c := by
  have he : (∫ _ : Angle, (1:ℝ) ∂torus) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simpa only [mode_zero,ite_true,Complex.ofReal_one] using mode_integral 0
  simpa only [mul_one,he] using integral_const_mul (μ := torus) c (fun _ => (1:ℝ))

theorem geometric_area (s : Finset Cell) :
    ∑ p ∈ s, (3/4:ℝ)^(p.1+p.2) ≤ 16 := by
  have he := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have hh (t : Finset ℕ) : ∑ n ∈ t, (3/4:ℝ)^n ≤ 4 := by
    have h := he.summable.sum_le_tsum t (fun _ _ => by positivity)
    rw [he.tsum_eq] at h
    exact h.trans (by norm_num)
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun _ hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  simp only [Finset.sum_product,pow_add,← Finset.mul_sum,← Finset.sum_mul]
  exact (mul_le_mul (hh _) (hh _) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)).trans
    (by norm_num)

variable {φ : Columns} {T : Operator}

theorem Tiny.bound (h : Tiny φ) : ColumnBound φ (1/6) := by
  intro s v
  have hb (θ : Angle) : ∑ p ∈ s, ‖φ p θ‖^2 ≤ 1/6 := by
    refine le_trans (b := ∑ p ∈ s, (1/16:ℝ)^2 * (3/4)^(p.1+p.2)) ?_ ?_
    · apply Finset.sum_le_sum
      intro p _
      refine (pow_le_pow_left₀ (norm_nonneg _) (h.2 p θ) 2).trans ?_
      rw [mul_pow,sq ((3/4:ℝ)^(p.1+p.2))]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num)
    · rw [← Finset.mul_sum]
      linarith only [geometric_area s]
  rw [← torus_scalar ((1/6)*_)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
  apply Eventually.of_forall
  intro θ
  exact (norm_sum_mul_sq s v (fun p => φ p θ)).trans
    ((mul_le_mul_of_nonneg_left (hb θ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
      (mul_comm _ _))

theorem tiny_coord (h : Tiny φ) (ht : Represents φ T) {u : Lattice} (hu : Rapid u)
    (p : Cell) :
    ‖(T u).val (liftCell p)‖ ≤ (3/4:ℝ)^(p.1+p.2) * (1+6*‖u‖^2) := by
  let c := (3/4:ℝ)^(p.1+p.2)
  have hc : 0 < c := by unfold c; positivity
  have hl : powerIntegral (φ p) ≤ c^2 := by
    rw [powerIntegral, ← torus_scalar (c^2)]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
    exact Eventually.of_forall fun θ => pow_le_pow_left₀ (norm_nonneg _)
      ((h.2 p θ).trans (mul_le_of_le_one_left hc.le (by norm_num))) _
  rw [ht.apply hu p]
  apply (mul_le_mul_iff_right₀ hc).mp
  have he := (power_product (h.1 p) (signal_continuous hu) c).trans
    (add_le_add hl (mul_le_mul_of_nonneg_left (power_signal hu) (sq_nonneg _)))
  change c * _ ≤ c * (c * _)
  linarith only [he, mul_nonneg hc.le
    (norm_nonneg (∫ θ, φ p θ * signal u θ ∂torus))]

theorem dense_le {f g : Lattice → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, Rapid u → f u ≤ g u) (u : Lattice) : f u ≤ g u := by
  have hsub : Set.range rapidSpace.subtypeL ⊆ {v | f v ≤ g v} := by
    rintro _ ⟨v,rfl⟩
    exact h _ v.property
  exact closure_minimal hsub (isClosed_le hf hg) (rapid_dense u)

theorem Tiny.smoothing (h : Tiny φ) (ht : Represents φ T) (u : Lattice) : Rapid (T u) := by
  have ho (x : Point) (hx : ¬ Quadrant x) : (T u).val x = 0 := by
    apply norm_le_zero_iff.mp
    exact dense_le (f := fun v => ‖(T v).val x‖) (g := fun _ => 0)
      (((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).continuous.comp T.continuous).norm)
      continuous_const (fun _ hu => by rw [ht.off hu hx,norm_zero]) u
  have hb (p : Cell) :
      ‖(T u).val (liftCell p)‖ ≤ (3/4:ℝ)^(p.1+p.2) * (1+6*‖u‖^2) :=
    dense_le (((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 (liftCell p)).continuous.comp T.continuous).norm)
      (by fun_prop) (fun _ hu => tiny_coord h ht hu p) u
  apply rapid_of_moments
  intro m
  have hs : Summable (fun p => radius (liftCell p)^m * ‖(T u).val (liftCell p)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (radius_pos _).le _)
      (norm_nonneg _)) ?_ ((geometric_cells m).mul_right (1+6*‖u‖^2))
    intro p
    rw [mul_assoc,← radius_lift]
    exact mul_le_mul_of_nonneg_left (hb p) (pow_nonneg (radius_pos _).le _)
  have he (x : Point) (hx : x ∉ Set.range liftCell) :
      radius x ^ m * ‖(T u).val x‖ = 0 := by
    rw [ho x (fun hh => hx ⟨_,lift_lower hh⟩), norm_zero, mul_zero]
  exact ((lift_injective.hasSum_iff (f := fun x => radius x^m * ‖(T u).val x‖) he).mp
    hs.hasSum).summable

end
end YoungRuns1a
