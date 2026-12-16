import AstraLive.YoungRuns1a.Lifted

namespace YoungRuns1a
open Filter
open scoped Topology
noncomputable section

def boxField (x y : ℂ) (d : Cell → ℂ) : FieldQ := fun i j => x^i*y^j*d (i,j)

variable {x y : Local → ℂ} {d : Cell → ℂ}

def normalizeDepth (x : Local → ℂ) (q : Local) : ℂ := x q / (3/4)

theorem normalized_norm {z : ℂ} (h : ‖z‖ ≤ 3/4) : ‖z/(3/4)‖ ≤ 1 := by
  rw [norm_div, show ‖(3/4:ℂ)‖ = 3/4 by norm_num, div_le_one (by norm_num)]
  exact h

theorem eval_depth {q : Local} (hx : ‖x q‖ ≤ 3/4) (hy : ‖y q‖ ≤ 3/4)
    (hd : ∀ p, ‖d p‖ ≤ 1) (m : ℕ) :
    Lifted m (boxField (x q) (y q) d)
      (evalPowers (normalizeDepth x) (normalizeDepth y) (depthCoeff m d) q) := by
  let c (p : Cell) := (normalizeDepth x q)^p.1 * (normalizeDepth y q)^p.2
  have hc (p) : ‖c p‖ ≤ 1 := by
    unfold c
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) (normalized_norm hx))).trans
        (pow_le_one₀ (norm_nonneg _) (normalized_norm hy))
  have hs : Summable (fun p => ‖depthCoeff m d p‖) := by simpa using depth_moments m hd 0
  have ht : Summable (fun p => c p • depthCoeff m d p) :=
    hs.of_norm_bounded (fun p => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc _))
  unfold Lifted
  funext z
  have he := ((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 z).hasSum ht.hasSum).tsum_eq
  change (∑' p, (c p • depthCoeff m d p : Lattice).val z) =
    (evalPowers (normalizeDepth x) (normalizeDepth y) (depthCoeff m d) q).val z at he
  rw [← he]
  by_cases h : Quadrant z
  · obtain ⟨p,rfl⟩ : ∃ p, liftCell p = z := ⟨_,lift_lower h⟩
    rw [fill_lift, tsum_eq_single p]
    · simp only [c, normalizeDepth, depthCoeff, delta, lp.coeFn_smul, Pi.smul_apply,
        lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one, weightedField, boxField,
        div_pow, pow_add]
      field_simp
    · intro t ht
      simp [depthCoeff,delta,lp.single_apply,show liftCell p ≠ liftCell t from
        fun h => ht (lift_injective h).symm]
  · rw [fill,ite_eq_right h]
    refine (tsum_eq_sum (s := ∅) ?_).trans (Finset.sum_empty)
    intro p _
    have hn : z ≠ liftCell p := by
      rintro rfl
      exact h (by simp [Quadrant,liftCell])
    simp [depthCoeff,delta,lp.single_apply,hn]

theorem smooth_box {a b : ℂ} (hx : Center x a) (hy : Center y b)
    (ha : ‖a‖ < 3/4) (hb : ‖b‖ < 3/4) (hd : ∀ p, ‖d p‖ ≤ 1) :
    SmoothQ (fun q => boxField (x q) (y q) d) := by
  have hn : ∀ᶠ q in 𝓝 0, ‖x q‖ ≤ 3/4 :=
    (hx.smooth.continuousAt.norm.eventually (gt_mem_nhds (show ‖x 0‖ < 3/4 by rw [hx.value]; exact ha))).mono
      fun _ => le_of_lt
  have hm : ∀ᶠ q in 𝓝 0, ‖y q‖ ≤ 3/4 :=
    (hy.smooth.continuousAt.norm.eventually (gt_mem_nhds (show ‖y 0‖ < 3/4 by rw [hy.value]; exact hb))).mono
      fun _ => le_of_lt
  intro m
  refine ⟨evalPowers (normalizeDepth x) (normalizeDepth y) (depthCoeff m d),
    near_powers ?_ ?_ (hn.mono fun _ => normalized_norm) (hm.mono fun _ => normalized_norm)
      (depth_moments _ hd), ?_⟩
  · exact hx.near.mono fun _ hh => hh.div_const _
  · exact hy.near.mono fun _ hh => hh.div_const _
  · filter_upwards [hn,hm] with q hq hq'
    exact eval_depth hq hq' hd _

end
end YoungRuns1a
