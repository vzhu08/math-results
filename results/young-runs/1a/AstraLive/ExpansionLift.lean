import AstraLive.PolarSplit

/-! Coefficients of a Hilbert-valued expansion lift to the intersection
of weighted spaces when the function admits a chart at each weight. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {u : ℝ → E} {a b : ℕ → E}

/-- Both choices use the same normalization of the angular amplitude.
In the ordinary radius the change of variables contributes a half. -/
def RadialInput (U : ℝ → E) (c d : ℝ) (v : E) :=
  CubicChart U c d v ∨ PolarChart U c d ((2 : ℝ) • v)

theorem RadialInput.expansion {U : ℝ → E} {c d : ℝ} {v : E}
    (h : RadialInput U c d v) (hc : 0 < c) :
    ∃ a b, SingleExpansion U a b ∧ (∀ i, i < 3 → b i = 0) ∧
      b 3 = (d^3 / c^4) • v ∧ a 0 = U 0 := by
  rcases h with h | h
  · exact h.expansion hc
  obtain ⟨a,b,he,hl,hb,ha⟩ := h.expansion hc
  refine ⟨a,b,he,hl,?_,ha⟩
  rw [hb, ← mul_smul, show d^3 / (2*c^4) * 2 = d^3 / c^4 by field_simp]

theorem SingleExpansion.in_range (h : SingleExpansion u a b) (T : E →L[ℂ] E)
    {c d : ℝ} (hc : 0 < c) (hl : ∃ w v, RadialInput w c d v ∧
      (fun s => T (w s)) =ᶠ[𝓝[>] (0 : ℝ)] u) (n : ℕ) :
    a n ∈ Set.range T ∧ b n ∈ Set.range T := by
  obtain ⟨w,v,hw,he⟩ := hl
  obtain ⟨A,B,h',_⟩ := hw.expansion hc
  obtain ⟨ha,hb⟩ := ((h'.map T).congr he).unique h
  exact ⟨⟨A n,congrFun ha n⟩,⟨B n,congrFun hb n⟩⟩

/-- The test space can be any intersection of ranges of bounded weight
inverses. No estimate uniform over the weight index is required. -/
def EveryWeightChart (W : ℕ → E →L[ℂ] E) (u : ℝ → E) (c d : ℝ) :=
  ∀ m, ∃ w v, RadialInput w c d v ∧
    (fun s => W m (w s)) =ᶠ[𝓝[>] (0 : ℝ)] u

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem RadialInput.lift {embed : V →ₗ[ℂ] E} {W : ℕ → E →L[ℂ] E}
    (range : ∀ x, (∀ m, x ∈ Set.range (W m)) → x ∈ Set.range embed)
    {c d : ℝ} {v : E} (hc : 0 < c) (h : RadialInput u c d v)
    (hw : EveryWeightChart W u c d) :
    ∃ A B : ℕ → V, SingleExpansion u (fun i => embed (A i)) (fun i => embed (B i)) ∧
      (∀ i, i < 3 → embed (B i) = 0) ∧ embed (B 3) = (d^3 / c^4) • v ∧
      embed (A 0) = u 0 := by
  obtain ⟨a,b,hu,hl,hb,ha⟩ := h.expansion hc
  choose A hA using fun i => range (a i) fun m => (hu.in_range (W m) hc (hw m) i).1
  choose B hB using fun i => range (b i) fun m => (hu.in_range (W m) hc (hw m) i).2
  exact ⟨A,B,by simpa only [hA,hB] using hu,fun i hi => (hB i).trans (hl i hi),
    (hB 3).trans hb,(hA 0).trans ha⟩

end YoungRuns
