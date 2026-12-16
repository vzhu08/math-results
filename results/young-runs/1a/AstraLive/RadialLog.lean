import AstraLive.MellinOrder

/-! The leading amplitude on the axis of the outer radial chart.
The two constants represent the quadratic radial coefficient and
the coefficient of s in the symbol. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def AxisRelation (f : ℝ × ℝ → E) (c d : ℝ) (v : E) : Prop :=
  ∀ᶠ y in 𝓝[>] (0 : ℝ), (c + d*y) • f (0,y) = v

variable {f : ℝ × ℝ → E} {c d : ℝ} {v : E}

omit [CompleteSpace E] in
theorem AxisRelation.at_zero (h : AxisRelation f c d v) (hf : Continuous f) :
    c • f (0,0) = v := by
  have hc : Continuous (fun y => (c + d*y) • f (0,y)) := by fun_prop
  have hu := tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0) (s := Ioi 0)
  simpa using tendsto_nhds_unique (hu.congr' h) (tendsto_const_nhds (x := v))

theorem AxisRelation.divide (h : AxisRelation f c d v) (hf : ContDiff ℝ ∞ f)
    (hc : c ≠ 0) : AxisRelation (divSecond f) c d ((-d/c) • v) := by
  have hz := h.at_zero hf.continuous
  filter_upwards [h, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy hp
  have hy' : y ≠ 0 := (show 0 < y from hp).ne'
  rw [divSecond_spec hf 0 y, smul_add, add_smul, hz, add_assoc,
    add_eq_left, mul_smul, smul_comm d y, smul_comm (c + d*y), ← smul_add,
    smul_eq_zero, or_iff_right hy', add_eq_zero_iff_eq_neg] at hy
  rw [← hz, ← mul_smul, div_mul_cancel₀ _ hc, neg_smul, hy, neg_neg]

theorem AxisRelation.iterate (h : AxisRelation f c d v) (hf : ContDiff ℝ ∞ f)
    (hc : c ≠ 0) (n : ℕ) :
    c • (divSecond^[n] f) (0,0) = (-d/c)^n • v := by
  induction n generalizing f v with
  | zero => simpa using h.at_zero hf.continuous
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (h.divide hf hc) (smooth_divSecond hf),
      ← mul_smul, pow_succ]

/-- The outer radial integral, with an arbitrary smooth term absorbing
the inner region and all regular contributions. The output includes
the actual constant and the first possible logarithm. -/
theorem cubic_radial_expansion {g : ℝ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : 0 < c) (h : AxisRelation f c d v) :
    ∃ a b, SingleExpansion (fun s => g s + mellin (radialWeight 3 f) s) a b ∧
      (∀ i, i < 3 → b i = 0) ∧ b 3 = (d^3 / c^4) • v ∧
      a 0 = g 0 + fromParam (fun x => x^2 • f (x,0)) 0 := by
  obtain ⟨a,b,he,hl,hb,ha⟩ := mellin_order 3 hf hg
  refine ⟨a,b,he,hl,?_,ha (by decide)⟩
  rw [hb]
  have hi := h.iterate hf hc.ne' 3
  have heq := congrArg (fun w => c⁻¹ • w) hi
  simp only [inv_smul_smul₀ hc.ne'] at heq
  rw [heq, ← mul_smul, ← neg_smul]
  congr 1
  field_simp


/-- Regular terms can include the entire inner region. Only the outer
part has a singular weight. This definition does not assume any expansion. -/
def CubicChart (U : ℝ → E) (c d : ℝ) (v : E) : Prop :=
  ∃ (f : ℝ × ℝ → E) (g : ℝ → E), ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    AxisRelation f c d v ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), U s = g s + mellin (radialWeight 3 f) s) ∧
    U 0 = g 0 + fromParam (fun x => x^2 • f (x,0)) 0

theorem CubicChart.expansion {U : ℝ → E} (hu : CubicChart U c d v) (hc : 0 < c) :
    ∃ a b, SingleExpansion U a b ∧ (∀ i, i < 3 → b i = 0) ∧
      b 3 = (d^3 / c^4) • v ∧ a 0 = U 0 := by
  obtain ⟨f,g,hf,hg,h,he,hz⟩ := hu
  obtain ⟨a,b,hu,hl,hb,ha⟩ := cubic_radial_expansion hf hg hc h
  exact ⟨a,b,hu.congr (EventuallyEq.symm he),hl,hb,ha.trans hz.symm⟩

end YoungRuns
