import AstraLive.WaveNormalization

/-! Each recursion extracts one affine polynomial in log s. Only
s times the next remainder must tend to zero. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem singleExpansion_rec {f : ℕ → ℝ → E} {a b : ℕ → E}
    (step : ∀ n : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1,
      f n s = a n + Real.log s • b n + s • f (n+1) s)
    (small : ∀ n, Tendsto (fun s : ℝ => s • f n s) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    SingleExpansion (f 0) a b := by
  have err (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 1) :
      f 0 s - ∑ i ∈ Finset.range (n+1), (s : ℂ)^i • (a i + logValue s • b i) =
        s^n • s • f (n+1) s := by
    simp only [logValue, ← Complex.ofReal_pow, Complex.coe_smul]
    induction n with
    | zero => simp [step 0 s hs]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, ← mul_smul, ← pow_succ,
        ← smul_sub, step (n+1) s hs, add_sub_cancel_left]
  intro n
  have ht := (small (n+1)).norm
  rw [norm_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  rw [err n s hs, norm_smul (s^n), Real.norm_of_nonneg (pow_nonneg hs.1.le _),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hs.1.ne')]

theorem SingleExpansion.congr {f g : ℝ → E} {a b : ℕ → E}
    (h : SingleExpansion f a b) (he : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    SingleExpansion g a b := by
  intro n
  apply (h n).congr'
  filter_upwards [he] with s hs
  rw [hs]

theorem SingleExpansion.add {f g : ℝ → E} {a b c d : ℕ → E}
    (h : SingleExpansion f a b) (h' : SingleExpansion g c d) :
    SingleExpansion (fun s => f s + g s) (fun n => a n + c n) (fun n => b n + d n) := by
  intro n
  have hu := (h n).add (h' n)
  rw [add_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    exact div_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hs) _)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hs) _)
  have hi (i : ℕ) : (s : ℂ)^i • (a i + c i + logValue s • (b i + d i)) =
      (s : ℂ)^i • (a i + logValue s • b i) + (s : ℂ)^i • (c i + logValue s • d i) := by
    simp only [smul_add]
    abel
  simp only [hi, Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  exact norm_add_le _ _

end YoungRuns
