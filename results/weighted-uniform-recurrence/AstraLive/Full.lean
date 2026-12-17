import AstraLive.Solution
import AstraLive.Normalize

noncomputable section
open Set Filter Topology
namespace URec

private theorem unpack_aux : Continuous unpack := by
  have pair : Continuous fromPair := by
    change Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold unpack
  fun_prop

theorem hausdorff_detector {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X] (x : X) (hx : x ≠ 0) :
    Detects x := by
  obtain ⟨f,cf,init,hom⟩ := observation x hx
  intro U hu
  have act : Continuous (fun w : ℂ × X => w.1 • w.2) := by fun_prop
  have pre : {w : ℂ × X | w.1 • w.2 ∈ U} ∈ 𝓝 (1, x) :=
    act.continuousAt.preimage_mem_nhds (by simpa using hu)
  obtain ⟨A, ha, W, hw, glue⟩ := mem_nhds_prod_iff.mp pre
  obtain ⟨b,cb,bx,bb,inside⟩ := bump x W hw
  have bbound (y) : |b y| ≤ 1 := (abs_of_nonneg (bb y).1).trans_le (bb y).2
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
  have gx : g x = 1 := by simp [g, init, bx]
  let H : X → V := fun y => pack (f y, g y)
  have both : (A ∩ {0}ᶜ) ×ˢ ({0}ᶜ : Set ℂ) ∈ 𝓝 ((1, 1) : ℂ × ℂ) :=
    mem_nhds_prod_iff.mpr ⟨_, inter_mem ha (compl_singleton_mem_nhds one_ne_zero),
      _, compl_singleton_mem_nhds one_ne_zero, Subset.rfl⟩
  have pb := unpack_aux.continuousAt.preimage_mem_nhds (x := pin)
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

theorem hausdorff_criterion (w : ℕ → ℂ) :
    (∀ (X : Type) [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
      [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X],
      ∀ (T : X →L[ℂ] X) (x : X), WRec w T x → Recurs T x) ↔ ¬ Obstruction w := by
  constructor
  · intro hall bad
    obtain ⟨hc,ha,hs,x,hx,hn⟩ := shift_witness w bad
    let T : Space →L[ℂ] Space := {
      toFun := shift
      map_add' := ha
      map_smul' := hs
      cont := hc }
    exact hn (hall Space T x hx)
  intro ok X _ _ _ _ _ _ T x h
  by_cases hx : x = 0
  · subst x
    intro U hu
    have he (n : ℕ) : T^[n] 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
    refine ⟨0, fun m => ⟨0, ?_⟩⟩
    change T^[m + (0 : Fin (0+1)).val] 0 ∈ U
    rw [he]
    exact mem_of_mem_nhds hu
  exact remove w ok T T.continuous (fun c y => map_smul T c y) x (hausdorff_detector x hx) h

end URec
