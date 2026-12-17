import AstraLive.Topology
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

namespace URec

open Topology Set Filter

private theorem unpack_cont : Continuous unpack := by
  have pair : Continuous fromPair := by
    change Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold unpack
  fun_prop

theorem metric_detector {X : Type} [MetricSpace X] [MulAction ℂ X] [ContinuousSMul ℂ X]
    (x : X) (f : X → ℂ) (cf : Continuous f) (init : f x = 1)
    (hom : ∀ (c : ℂ) y, f (c • y) = c * f y) : Detects x := by
  intro U hu
  have act : Continuous (fun w : ℂ × X => w.1 • w.2) := by fun_prop
  have pre : {w : ℂ × X | w.1 • w.2 ∈ U} ∈ 𝓝 (1, x) :=
    act.continuousAt.preimage_mem_nhds (by simpa using hu)
  obtain ⟨A, ha, W, hw, glue⟩ := mem_nhds_prod_iff.mp pre
  obtain ⟨δ, dpos, incl⟩ := Metric.mem_nhds_iff.mp hw
  let b : X → ℝ := fun y => max 0 (1 - dist y x / δ)
  have cb : Continuous b := by unfold b; fun_prop
  have bbound : ∀ y, |b y| ≤ 1 := by
    intro y
    have hn : 0 ≤ dist y x / δ := div_nonneg dist_nonneg dpos.le
    rw [abs_of_nonneg (show 0 ≤ b y from le_max_left _ _)]
    exact max_le zero_le_one (by linarith)
  have inside : ∀ y, b y ≠ 0 → y ∈ W := by
    intro y hy
    apply incl
    change dist y x < δ
    by_contra h
    have ge : 1 ≤ dist y x / δ := (one_le_div dpos).mpr (le_of_not_gt h)
    exact hy (max_eq_left (by linarith))
  let g : X → ℂ := fun y => f y * (b ((f y)⁻¹ • y) : ℂ)
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : f y = 0
    · have upper : ∀ v, ‖g v‖ ≤ ‖f v‖ := by
        intro v
        unfold g
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (bbound _)
      have h0 : g y = 0 := by simp [g, h]
      change Tendsto g (𝓝 y) (𝓝 (g y))
      rw [h0]
      apply squeeze_zero_norm upper
      have t := (cf.tendsto y).norm
      simpa [h] using t
    · unfold g
      fun_prop (disch := assumption)
  have gh : ∀ (c : ℂ) y, g (c • y) = c * g y := by
    intro c y
    unfold g
    rw [hom]
    by_cases hc : c = 0
    · simp [hc]
    rw [mul_inv_rev, smul_smul, mul_assoc _ c⁻¹ c, inv_mul_cancel₀ hc, mul_one, mul_assoc]
  have gx : g x = 1 := by simp [g, init, b]
  let H : X → V := fun y => pack (f y, g y)
  have both : (A ∩ {0}ᶜ) ×ˢ ({0}ᶜ : Set ℂ) ∈ 𝓝 ((1, 1) : ℂ × ℂ) :=
    mem_nhds_prod_iff.mpr ⟨_, inter_mem ha (compl_singleton_mem_nhds one_ne_zero),
      _, compl_singleton_mem_nhds one_ne_zero, Subset.rfl⟩
  have pb := unpack_cont.continuousAt.preimage_mem_nhds (x := pin)
    (t := (A ∩ {0}ᶜ) ×ˢ ({0}ᶜ : Set ℂ))
    (by simpa [unpack, fromPair, pin, Complex.mk_eq_add_mul_I] using both)
  obtain ⟨ρ, rpos, accepts⟩ := Metric.mem_nhds_iff.mp pb
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt rpos
  refine ⟨H, p, ?_, ?_, ?_, ?_⟩
  · unfold H pack
    fun_prop
  · simp [H, pack, init, gx, pin]
  · intro c y
    unfold H
    rw [hom, gh]
    rfl
  · intro y hy
    have both' : (f y ∈ A ∧ f y ≠ 0) ∧ g y ≠ 0 :=
      accepts (show H y ∈ Metric.ball pin ρ from lt_trans hy hp)
    have inW := inside ((f y)⁻¹ • y) (by
      intro he
      exact both'.2 (by simp [g, he]))
    have t : f y • ((f y)⁻¹ • y) ∈ U := glue (a := (f y, (f y)⁻¹ • y)) ⟨both'.1.1, inW⟩
    rwa [smul_smul, mul_inv_cancel₀ both'.1.2, one_smul] at t

end URec
