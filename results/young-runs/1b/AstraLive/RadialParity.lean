import AstraLive.MellinExpansion

/-! Parity survives smooth division with the sign changed in the
coordinate of division. The endpoint follows by continuity. -/
noncomputable section
namespace YoungRuns

open Set Filter intervalIntegral
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem cancel_parameter {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, x • f x = x • g x) (x : ℝ) : f x = g x := by
  have he (s : ℝ) (hs : s ≠ 0) : f s = g s := by
    have ht := congrArg (fun v => s⁻¹ • v) (h s)
    simpa only [inv_smul_smul₀ hs] using ht
  by_cases hx : x = 0
  · subst x
    have hv : f =ᶠ[𝓝[>] (0 : ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
      exact he s (show 0 < s from hs).ne'
    exact tendsto_nhds_unique ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' hv.symm)
  · exact he x hx

variable {f : ℝ × ℝ → E} {ε : ℝ}

theorem divAxis_first (hf : ContDiff ℝ ∞ f) (h : ∀ x y, f (-x,y) = ε • f (x,y))
    (x y : ℝ) : divAxis f (-x,y) = (-ε) • divAxis f (x,y) := by
  have hd := (smooth_divAxis hf).continuous
  refine cancel_parameter (f := fun s => divAxis f (-s,y))
    (g := fun s => (-ε) • divAxis f (s,y)) (by fun_prop) (by fun_prop) ?_ x
  intro s
  have ht := h s y
  have hz := h 0 y
  rw [neg_zero] at hz
  rw [divAxis_spec hf (-s) y, divAxis_spec hf s y, smul_add, ← hz, add_right_inj,
    neg_smul] at ht
  rw [neg_smul, smul_neg, smul_comm s ε, ← ht, neg_neg]

theorem divAxis_second (hf : ContDiff ℝ ∞ f) (h : ∀ x y, f (x,-y) = ε • f (x,y))
    (x y : ℝ) : divAxis f (x,-y) = ε • divAxis f (x,y) := by
  have hd := (smooth_divAxis hf).continuous
  refine cancel_parameter (f := fun s => divAxis f (s,-y))
    (g := fun s => ε • divAxis f (s,y)) (by fun_prop) (by fun_prop) ?_ x
  intro s
  have ht := h s y
  rw [divAxis_spec hf s (-y), divAxis_spec hf s y, smul_add, h 0 y, add_right_inj] at ht
  rw [smul_comm s ε, ht]

theorem divSecond_first (hf : ContDiff ℝ ∞ f) (h : ∀ x y, f (-x,y) = ε • f (x,y))
    (x y : ℝ) : divSecond f (-x,y) = ε • divSecond f (x,y) :=
  divAxis_second (f := f ∘ Prod.swap) (hf.comp (contDiff_snd.prodMk contDiff_fst))
    (fun u v => h v u) y x

theorem divSecond_second (hf : ContDiff ℝ ∞ f) (h : ∀ x y, f (x,-y) = ε • f (x,y))
    (x y : ℝ) : divSecond f (x,-y) = (-ε) • divSecond f (x,y) :=
  divAxis_first (f := f ∘ Prod.swap) (hf.comp (contDiff_snd.prodMk contDiff_fst))
    (fun u v => h v u) y x

theorem smoothQuot_parity {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (h : ∀ x, g (-x) = ε • g x) (x : ℝ) :
    smoothQuot g (-x) = (-ε) • smoothQuot g x :=
  divAxis_first (f := fun p => g p.1) (hg.comp contDiff_fst) (fun u _ => h u) x 0

omit [CompleteSpace E] in
theorem fromParam_even {g : ℝ → E} (hg : Continuous g) (h : ∀ x, g (-x) = -g x)
    (x : ℝ) : fromParam g (-x) = fromParam g x := by
  have h₁ : (∫ y in (0 : ℝ)..-x, g y) = ∫ y in (0 : ℝ)..x, g y := by
    have he := integral_comp_neg (a := (0 : ℝ)) (b := x) g
    simp only [neg_zero, h, integral_neg] at he
    rw [integral_symm 0 (-x)] at he
    exact (neg_injective he).symm
  unfold fromParam
  rw [← integral_add_adjacent_intervals (hg.intervalIntegrable (-x) 0)
    (hg.intervalIntegrable 0 1), ← integral_add_adjacent_intervals
    (hg.intervalIntegrable x 0) (hg.intervalIntegrable 0 1),
    integral_symm 0 (-x), integral_symm 0 x, h₁]

end YoungRuns
