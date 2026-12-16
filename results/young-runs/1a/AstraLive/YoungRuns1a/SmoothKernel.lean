import AstraLive.YoungRuns1a.HeavyShift

namespace YoungRuns1a
open Filter Set
open scoped Topology ContDiff
noncomputable section

theorem univariate_powers {z : Local → ℂ} (hz : UnitField z) (v : ℕ → Lattice)
    (hv : ∀ k : ℕ, Summable (fun n : ℕ => ((n:ℝ)+1)^k * ‖v n‖)) :
    ContDiff ℝ ∞ (fun q => ∑' n : ℕ, z q^(n+1) • v n) := by
  choose C hC using JetBound.exists_of_compact hz.smooth hz.compact hz.norm
  refine contDiff_tsum (f := fun n q => z q^(n+1) • v n)
    (v := fun k n => (C k)^k * (((n:ℝ)+1)^k * ‖v n‖))
    (fun n => (hz.smooth.pow _).smul contDiff_const) (fun k _ => (hv k).mul_left _) ?_
  intro k n x _
  refine (((hC k).pow (n+1)).scale (v n) x).trans_eq ?_
  rw [Nat.cast_succ,mul_pow,mul_comm _ (C k^k),mul_assoc]

theorem radial_unit :
    ∃ z : Local → ℂ, UnitField z ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ), z (s,0) = radialT s / (3/4) := by
  have hh : SmoothNear (fun q : Local => radialT q.1 / (3/4)) :=
    radial_center.near.mono fun _ h => h.div_const _
  have he : ∀ᶠ q : Local in 𝓝 0, ‖radialT q.1 / (3/4)‖ ≤ 1 := by
    refine (radial_center.smooth.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖radialT (0:Local).1‖ < 3/4 by norm_num [radialT]))).mono ?_
    exact fun _ h => normalized_norm (le_of_lt h)
  obtain ⟨z,hz,h⟩ := hh.unit he
  have ht : Tendsto (fun s : ℝ => (s,(0:Angle))) (𝓝[≥] (0:ℝ)) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  exact ⟨z,hz,ht.eventually h⟩

def heavyJump (V : ℕ → Lattice) (n : ℕ) :=
  jumpTerm (3/4:ℂ) n • V n

theorem heavyJump_moments {m : ℕ} {D : ℝ} {V : ℕ → Lattice}
    (h : ∀ n : ℕ, ‖V n‖ ≤ (6*((n:ℝ)+1))^m * D) (k : ℕ) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k * ‖heavyJump V n‖) := by
  have he : Function.Injective (fun n : ℕ => (n,(0:ℕ))) := fun _ _ he => congrArg Prod.fst he
  have hs := ((geometric_cells (m+k)).comp_injective he).mul_right (6^m*D)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hs
  intro n
  have hc : ‖jumpTerm (3/4:ℂ) n‖ ≤ (3/4:ℝ)^n := by
    rw [jumpTerm,norm_mul,norm_pow,show ‖(3/4:ℂ)‖ = 3/4 by norm_num,pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (norm_cycle _)).trans
      (mul_le_of_le_one_right (by positivity) (by norm_num))
  rw [heavyJump,norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hc (h n) (norm_nonneg _) (by positivity))
    (by positivity)).trans_eq ?_
  simp only [Function.comp_apply,size,Nat.cast_zero,add_zero,mul_pow,pow_add,add_comm (1:ℝ)]
  ring

theorem regular_weight {u : Lattice} (hu : Rapid u) (i : Fin 3) :
    RegularPart (fun s => runWeight (weightedStep (radialT s) i) u) := by
  intro m
  choose V hV hb using fun n : ℕ => heavy_shift_bound hu (displacement i (n+1)) m
  have hv : ∀ k : ℕ, Summable (fun n : ℕ => ((n:ℝ)+1)^k * ‖heavyJump V n‖) :=
    heavyJump_moments (m := m) (D := ‖heavy m u‖) fun n => (hb n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (by norm_num) (radius_pos _).le)
          (by linarith [radius_displacement i n]) _) (norm_nonneg _))
  obtain ⟨z,hz,he⟩ := radial_unit
  refine ⟨_,(univariate_powers hz _ hv).comp (contDiff_id.prodMk (contDiff_const (c := (0:Angle)))),?_⟩
  filter_upwards [he,Icc_mem_nhdsGE (by norm_num : (0:ℝ) < 1/2)] with s hs ht
  intro x
  have summ : Summable (fun n : ℕ => ‖heavyJump V n‖) := by simpa using hv 0
  have hv' : Summable (fun n : ℕ => z (s,0)^(n+1) • heavyJump V n) := by
    apply summ.of_norm_bounded
    intro n
    rw [norm_smul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hz.norm _))
  have hh := (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).hasSum hv'.hasSum
  apply hh.unique
  refine ((run_entry (radiusG_le ht) u x i).mul_left ((radius x : ℂ)^m)).congr_fun ?_
  intro n
  change (z (s,0) ^ (n+1) • heavyJump V n : Lattice).val x = _
  simp only [heavyJump,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hV,hs,jumpTerm,div_pow]
  field_simp

theorem regular_kernel {u : Lattice} (hu : Rapid u) :
    RegularPart (fun s => L (radialT s) u) := by
  simp only [L,walkKernel,Fin.sum_univ_three,sub_apply,one_apply_eq_self,add_apply]
  exact (RegularPart.const hu).sub
    (((regular_weight hu 0).add (regular_weight hu 1)).add (regular_weight hu 2))

end
end YoungRuns1a
