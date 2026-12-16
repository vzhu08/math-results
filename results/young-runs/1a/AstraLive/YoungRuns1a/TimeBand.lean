import AstraLive.YoungRuns1a.TimeDeriv

namespace YoungRuns1a
open Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem size_bound (r : Order3) (p : Cell) :
    size p ≤ 11 * radius (bandFreq r p) := by
  have hh := gap_bound (bandFreq r p) 0
  have hz : gaps 0 = 0 := by decide
  rw [hz,sub_zero,sub_zero,bandFreq,strictFreq,gaps_freq (by omega) (by omega)] at hh
  refine le_trans ?_ hh
  simp only [size,radius,Int.norm_eq_abs]
  push_cast
  linarith [le_abs_self ((p.1:ℝ)+1),le_abs_self ((p.2:ℝ)+1)]

structure RapidCells (f : Cell → ℝ → ℂ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (f p)
  decay : ∀ k m : ℕ, ∃ C : ℝ, ∀ p s, size p^m * ‖iteratedDeriv k (f p) s‖ ≤ C

theorem modeTerm_rapid {F B : Varying} (hf : TimeTest F) (hb : ContDiff ℝ ∞ B)
    (hn : ∀ q, ‖B q‖ ≤ 3/4) (i : Band) :
    RapidCells (fun p => modeTerm F B (depth i.2 p) (bandFreq i.1 p)) := by
  refine ⟨fun _ => modeTerm_smooth hf hb _ _,?_⟩
  intro k m
  obtain ⟨C,hC⟩ := time_deriv_decay hb hn k m 0 hf
  simp only [pow_zero,one_mul] at hC
  refine ⟨11^m*C,fun p s => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold size; positivity)
    (size_bound i.1 p) m) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ _ _) (by positivity)

variable {f : Cell → ℝ → ℂ}

def cellVector (m : ℕ) (p : Cell) := (size p : ℂ)^m • delta (liftCell p)

theorem norm_cellVector (m : ℕ) (p : Cell) : ‖cellVector m p‖ = size p^m := by
  rw [cellVector,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (by unfold size; positivity),delta,lp.norm_single (by norm_num),norm_one,mul_one]

theorem RapidCells.majorant (h : RapidCells f) (k m : ℕ) :
    ∃ b : Cell → ℝ, Summable b ∧
      ∀ p s, ‖iteratedDeriv k (f p) s • cellVector m p‖ ≤ b p := by
  obtain ⟨C,hC⟩ := h.decay k (4+m)
  refine ⟨_,(summable_radius.comp_injective lift_injective).mul_left C,fun p s => ?_⟩
  rw [Function.comp_apply,radius_lift,norm_smul,norm_cellVector,← mul_div_assoc,mul_one,
    le_div_iff₀ (by unfold size; positivity)]
  rw [mul_comm _ (size p^4),mul_comm _ (size p^m),← mul_assoc,← pow_add]
  exact hC p s

def cellSum (m : ℕ) (f : Cell → ℝ → ℂ) (s : ℝ) :=
  ∑' p : Cell, f p s • cellVector m p

theorem RapidCells.smooth_sum (h : RapidCells f) (m : ℕ) : ContDiff ℝ ∞ (cellSum m f) := by
  choose b hb he using fun k => h.majorant k m
  refine contDiff_tsum (f := fun p s => f p s • cellVector m p)
    (v := b) (fun p => (h.smooth p).smul contDiff_const) (fun k _ => hb k) ?_
  intro k p s _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_smul_const
    ((h.smooth p).contDiffAt.of_le (by simp : (k:ℕ∞ω) ≤ ∞))]
  exact he _ _ _

theorem RapidCells.coord (h : RapidCells f) (m : ℕ) (s : ℝ) (x : Point) :
    (cellSum m f s).val x = (radius x : ℂ)^m * fill (fun p => f p s) x := by
  obtain ⟨b,hb,he⟩ := h.majorant 0 m
  simp only [iteratedDeriv_zero] at he
  have ht : Summable (fun p : Cell => f p s • cellVector m p) :=
    hb.of_norm_bounded fun p => he p s
  have hh := ((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).hasSum ht.hasSum).tsum_eq
  change (∑' p, (f p s • cellVector m p : Lattice).val x) = (cellSum m f s).val x at hh
  rw [← hh]
  by_cases hx : Quadrant x
  · obtain ⟨p,rfl⟩ : ∃ p, liftCell p = x := ⟨_,lift_lower hx⟩
    rw [tsum_eq_single p,fill_lift,radius_lift]
    · simp [cellVector,delta,lp.single_apply,mul_comm]
    · intro t ht
      simp [cellVector,delta,lp.single_apply,show liftCell p ≠ liftCell t from
        fun h => ht (lift_injective h).symm]
  · rw [fill,ite_eq_right hx,mul_zero]
    refine (tsum_eq_sum (s := ∅) ?_).trans Finset.sum_empty
    intro p _
    have hn : x ≠ liftCell p := by
      rintro rfl
      exact hx (by simp [Quadrant,liftCell])
    simp [cellVector,delta,lp.single_apply,hn]

end
end YoungRuns1a
