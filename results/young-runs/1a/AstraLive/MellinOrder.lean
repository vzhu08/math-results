import AstraLive.MellinExpansion

/-! An extra x^d in the radial numerator delays the first possible
logarithm to order d. Its coefficient is a one-variable divided difference. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def insertTerm (c : E) (a : ℕ → E) : ℕ → E
  | 0 => c
  | n+1 => a n

theorem SingleExpansion.shift {f : ℝ → E} {a b : ℕ → E}
    (h : SingleExpansion f a b)
    (hs : Tendsto (fun s : ℝ => s • f s) (𝓝[>] 0) (𝓝 0)) (c : E) :
    SingleExpansion (fun s => c + s • f s) (insertTerm c a) (insertTerm 0 b) := by
  intro n
  cases n with
  | zero =>
    simpa [insertTerm] using hs.norm
  | succ n =>
    apply (h n).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    have hp : 0 < s := hs
    rw [Finset.sum_range_succ' _ (n+1)]
    simp only [insertTerm, pow_zero, smul_zero, add_zero, one_smul,
      pow_succ' (s : ℂ), mul_smul, ← Finset.smul_sum, Complex.coe_smul]
    rw [add_comm _ c, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hp.le, pow_succ' s, mul_div_mul_left _ _ hp.ne']

def radialWeight (d : ℕ) (f : ℝ × ℝ → E) (p : ℝ × ℝ) := p.1^d • f p

variable [CompleteSpace E] {f : ℝ × ℝ → E} {g : ℝ → E}

omit [CompleteSpace E] in
theorem smooth_weight (hf : ContDiff ℝ ∞ f) (d : ℕ) :
    ContDiff ℝ ∞ (radialWeight d f) := (contDiff_fst.pow d).smul hf

theorem mellin_order_step (hf : ContDiff ℝ ∞ f) (d : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mellin (radialWeight (d+1) f) s =
      fromParam (fun x => x^d • f (x,0)) s + s • mellin (radialWeight d (divSecond f)) s := by
  have ha : Continuous (fun x : ℝ => x^d • f (x,0)) :=
    (continuous_id.pow d).smul (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have he (x y : ℝ) : radialWeight (d+1) f (x,y) =
      0 + x • x^d • f (x,0) + y • (0 : E) + (x*y) • radialWeight d (divSecond f) (x,y) := by
    simp only [radialWeight, divSecond_spec hf x y, smul_add, smul_zero, add_zero, zero_add,
      ← mul_smul, pow_succ' x, mul_right_comm x y]
  have hm := mellin_step (smooth_weight (smooth_divSecond hf) d).continuous ha
    (continuous_const (y := (0 : E))) he hs.1 hs.2.le
  simpa [fromParam] using hm

theorem mellin_order (d : ℕ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∃ a b, SingleExpansion (fun s => g s + mellin (radialWeight d f) s) a b ∧
      (∀ i, i < d → b i = 0) ∧ b d = -(divSecond^[d] f) (0,0) ∧
      (0 < d → a 0 = g 0 + fromParam (fun x => x^(d-1) • f (x,0)) 0) := by
  induction d generalizing f g with
  | zero =>
    obtain ⟨a,b,h,hb⟩ := mellin_expansion hf hg
    have he : radialWeight 0 f = f := by ext; simp [radialWeight]
    rw [he]
    exact ⟨a,b,h,by simp,hb,by simp⟩
  | succ d ih =>
    let k (s : ℝ) := g s + fromParam (fun x => x^d • f (x,0)) s
    have hk : ContDiff ℝ ∞ k :=
      hg.add (smooth_fromParam ((contDiff_id.pow d).smul
        (hf.comp (contDiff_id.prodMk contDiff_const))))
    obtain ⟨a,b,h,hl,hb,_⟩ := ih (smooth_divSecond hf) (smooth_smoothQuot hk)
    let D : MellinState E :=
      ⟨radialWeight d (divSecond f), smoothQuot k,
        smooth_weight (smooth_divSecond hf) d, smooth_smoothQuot hk⟩
    refine ⟨insertTerm (k 0) a,insertTerm 0 b, (h.shift D.small (k 0)).congr ?_, ?_, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
      rw [mellin_order_step hf d hs, smul_add, ← add_assoc, ← smoothQuot_spec hk s]
      exact add_assoc _ _ _
    · rintro (_|i) hi
      · rfl
      · exact hl i (by omega)
    · rw [Function.iterate_succ_apply]
      exact hb
    · intro _
      rfl

end YoungRuns
