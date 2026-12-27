import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

noncomputable section

open Filter
open scoped Topology NNReal ENNReal

namespace BarNatan
namespace PlaneDivision

private abbrev E := ℝ × ℝ
private abbrev Form (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ

private def proj : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

@[simp] private lemma proj_apply (h : E) : proj h = (h.1, 0) := rfl

private lemma proj_bound : ‖proj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun h => ?_)
  simp [Prod.norm_def]

/-- Vectors before slot `i` are projected to the horizontal axis.
Those after it stay unchanged. -/
private def leg {n : ℕ} (i : Fin (n + 1)) (j : Fin n) : E →L[ℝ] E :=
  if (i.succAbove j).val < i.val then proj else ContinuousLinearMap.id ℝ E

/-- Insert the vertical unit vector into slot `i`. -/
private def term {n : ℕ} (L : Form (n + 1)) (i : Fin (n + 1)) : Form n :=
  (L.curryMid i (0, 1)).compContinuousLinearMap (leg i)

private lemma term_bound {n : ℕ} (L : Form (n + 1)) (i : Fin (n + 1)) :
    ‖term L i‖ ≤ ‖L‖ := by
  have h : (∏ j, ‖leg i j‖) ≤ 1 := by
    have hh : (∏ j, ‖leg i j‖) ≤ ∏ _ : Fin n, (1 : ℝ) := by
      gcongr with j
      unfold leg
      split
      · exact proj_bound
      · simp
    simpa using hh
  calc
    _ ≤ ‖L.curryMid i (0, 1)‖ * ∏ j, ‖leg i j‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖L.curryMid i (0, 1)‖ := mul_le_of_le_one_right (norm_nonneg _) h
    _ ≤ ‖L.curryMid i‖ * ‖((0, 1) : E)‖ := (L.curryMid i).le_opNorm _
    _ = ‖L‖ := by simp [Prod.norm_def]

private def row {n : ℕ} (h : E) (k : ℕ) (j : Fin (n + 1)) : E :=
  if j.val < k then proj h else h

private lemma step {n : ℕ} (L : Form (n + 1)) (h : E) (i : Fin (n + 1)) :
    L (row h i.val) - L (row h (i.val + 1)) = h.2 * term L i (fun _ => h) := by
  let u : Fin n → E := fun j => leg i j h
  have h₁ : row h i.val = i.insertNth h u := by
    apply Fin.eq_insertNth_iff.mpr
    refine ⟨by simp [row], ?_⟩
    funext j
    simp [Fin.removeNth, row, u, leg]
    split <;> rfl
  have h₂ : row h (i.val + 1) = i.insertNth (proj h) u := by
    apply Fin.eq_insertNth_iff.mpr
    refine ⟨by simp [row], ?_⟩
    funext j
    have ne : (i.succAbove j).val ≠ i.val := fun e => Fin.succAbove_ne i j (Fin.ext e)
    have he : (i.succAbove j).val < i.val + 1 ↔ (i.succAbove j).val < i.val := by omega
    simp [Fin.removeNth, row, u, leg, he]
    split <;> rfl
  have hv : h - proj h = h.2 • ((0, 1) : E) := by ext <;> simp
  rw [h₁, h₂]
  change L.curryMid i h u - L.curryMid i (proj h) u = h.2 * L.curryMid i (0, 1) u
  rw [← sub_apply, ← map_sub, hv, map_smul]
  rfl

private def quotient (p : FormalMultilinearSeries ℝ E ℝ) : FormalMultilinearSeries ℝ E ℝ :=
  fun n => ∑ i, term (p (n + 1)) i

/-- Telescope the change in a multilinear form by projecting one slot at a time. -/
private lemma diag (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) (h : E) :
    p (n + 1) (fun _ => h) - p (n + 1) (fun _ => proj h) =
      h.2 * quotient p n (fun _ => h) := by
  let L : Form (n + 1) := p (n + 1)
  have he : (row h (n + 1) : Fin (n + 1) → E) = fun _ => proj h := by
    funext i
    exact ite_eq_left i.isLt
  have h0 : (row h 0 : Fin (n + 1) → E) = fun _ => h := by
    funext i
    simp [row]
  unfold quotient
  rw [sum_apply, Finset.mul_sum]
  simp_rw [← step]
  rw [Fin.sum_univ_eq_sum_range (fun k => L (row h k) - L (row h (k + 1))),
    Finset.sum_range_sub' (fun k => L (row h k)), h0, he]

private lemma quotient_bound (p : FormalMultilinearSeries ℝ E ℝ) (n : ℕ) :
    ‖quotient p n‖ ≤ (2 : ℝ) ^ n * ‖p (n + 1)‖ := by
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n) : n + 1 ≤ 2 ^ n)
  calc
    _ ≤ ∑ i : Fin (n + 1), ‖term (p (n + 1)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (n + 1), ‖p (n + 1)‖ := Finset.sum_le_sum fun i _ => term_bound _ _
    _ = ((n + 1 : ℕ) : ℝ) * ‖p (n + 1)‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- Halving any smaller positive radius absorbs the cost of summing over slots. -/
private lemma radius_pos (p : FormalMultilinearSeries ℝ E ℝ) (hp : 0 < p.radius) :
    0 < (quotient p).radius := by
  obtain ⟨r, h0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr₀ : 0 < (r : ℝ) := by simp [ENNReal.coe_pos.mp h0]
  obtain ⟨C, _, hc⟩ := p.norm_mul_pow_le_of_lt_radius hr
  have hpos : 0 < (↑(r / 2) : ℝ≥0∞) := ENNReal.coe_pos.mpr (half_pos (ENNReal.coe_pos.mp h0))
  refine hpos.trans_le ((quotient p).le_radius_of_bound (C / r) fun n => ?_)
  rw [le_div_iff₀ hr₀]
  calc
    _ ≤ ((2 : ℝ) ^ n * ‖p (n + 1)‖) * ((↑(r / 2) : ℝ) ^ n) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (quotient_bound p n)
        (by positivity)) hr₀.le
    _ = ‖p (n + 1)‖ * (r : ℝ) ^ (n + 1) := by
      rw [NNReal.coe_div, NNReal.coe_ofNat, pow_succ, mul_comm ((2 : ℝ) ^ n),
          mul_assoc ‖p (n + 1)‖, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
          mul_assoc]
    _ ≤ C := hc _

private lemma local_difference {g : E → ℝ} {x : E} {p : FormalMultilinearSeries ℝ E ℝ}
    {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p x r) (hr : 0 < (quotient p).radius) :
    ∀ᶠ h : E in 𝓝 0, g (x + h) - g (x + proj h) = h.2 * (quotient p).sum h := by
  have ht : Tendsto proj (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using proj.continuous.tendsto 0
  filter_upwards [hg.eventually_hasSum, ht.eventually hg.eventually_hasSum,
    Metric.eball_mem_nhds (0 : E) hr] with h h₁ h₂ h₃
  have hs : HasSum (fun n => p n (fun _ => h) - p n (fun _ => proj h))
      (g (x + h) - g (x + proj h)) := h₁.sub h₂
  have hc : p 0 (fun _ => h) = p 0 (fun _ => proj h) := by
    apply congrArg (p 0)
    funext i
    exact Fin.elim0 i
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, hc, sub_self, sub_zero] at hs'
  exact hs'.unique ((((quotient p).hasSum h₃).mul_left h.2).congr_fun (fun n => diag p n h))

private lemma local_division {g : E → ℝ} {x : E} (hg : AnalyticAt ℝ g x)
    (hx : x.2 = 0) (hz : ∀ u, g (u, 0) = 0) :
    ∃ f : E → ℝ, AnalyticAt ℝ f x ∧ g =ᶠ[𝓝 x] (Prod.snd * f) := by
  obtain ⟨p, r, hp⟩ := hg
  have hr := radius_pos p (hp.r_pos.trans_le hp.r_le)
  refine ⟨fun z => (quotient p).sum (z - x), ?_, ?_⟩
  · have hf : AnalyticAt ℝ (quotient p).sum (x - x) := by
      simpa using ((quotient p).hasFPowerSeriesOnBall hr).analyticAt
    exact hf.comp (f := fun z => z - x) (analyticAt_id.sub analyticAt_const)
  · have ht : Tendsto (fun z => z - x) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun z : E => z - x) := continuous_id.sub continuous_const
      simpa only [sub_self] using hc.tendsto x
    filter_upwards [ht.eventually (local_difference hp hr)] with z he
    have hz' : g (x + proj (z - x)) = 0 := by
      have heq : x + proj (z - x) = (z.1, 0) := by ext <;> simp [hx]
      rw [heq, hz]
    change g z = z.2 * (quotient p).sum (z - x)
    simpa only [add_sub_cancel, hz', Prod.snd_sub, hx, sub_zero] using he

private def extension (g : E → ℝ) (x : E) : ℝ :=
  if x.2 = 0 then fderiv ℝ g x (0, 1) else g x / x.2

/-- Every local analytic factor agrees on the axis with the vertical derivative. -/
private lemma agree {g f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x)
    (he : g =ᶠ[𝓝 x] (Prod.snd * f)) : f x = extension g x := by
  unfold extension
  split
  · rename_i hx
    have hd := (hasFDerivAt_snd.mul hf.differentiableAt.hasFDerivAt).fderiv
    rw [he.fderiv_eq, hd]
    simp [hx]
  · rename_i hx
    rw [he.eq_of_nhds, Pi.mul_apply, mul_div_cancel_left₀ _ hx]

private lemma extension_analytic {g : E → ℝ} {x : E} (hg : AnalyticAt ℝ g x)
    (hz : ∀ u, g (u, 0) = 0) : AnalyticAt ℝ (extension g) x := by
  by_cases hx : x.2 = 0
  · obtain ⟨f, hf, he⟩ := local_division hg hx hz
    apply hf.congr
    filter_upwards [hf.eventually_analyticAt, he.eventually_nhds] with y hy he'
    exact agree hy he'
  · apply (hg.div analyticAt_snd hx).congr
    filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with y hy
    simp [extension, hy]

end PlaneDivision

/-- An everywhere real analytic function vanishing on the horizontal axis
has an everywhere real analytic quotient by the second coordinate. -/
theorem plane_divide (g : ℝ × ℝ → ℝ) (ha : ∀ p, AnalyticAt ℝ g p) (hz : ∀ x, g (x,0) = 0) :
    ∃ q : ℝ × ℝ → ℝ, (∀ p, AnalyticAt ℝ q p) ∧ ∀ x y, g (x,y) = y * q (x,y) := by
  refine ⟨PlaneDivision.extension g, fun p => PlaneDivision.extension_analytic (ha p) hz, ?_⟩
  intro x y
  by_cases hy : y = 0
  · simp [hy, hz]
  · simp [PlaneDivision.extension, hy, mul_div_cancel₀ _ hy]

end BarNatan
