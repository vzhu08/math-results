import AstraLive.Terminal
import AstraLive.Convert
import AstraLive.GapInequality
import AstraLive.Small
import AstraLive.AtomicGap

open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh

variable {c T : ℝ} {b : ℕ → ℝ} {μ ν : Bool → Measure ℝ}

lemma strict : StrictAnti X := by
  intro s t h
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos (by positivity)))

lemma ev_cts {N : ℕ} (q : Fin N → ℝ) : Continuous (ev N q) := by
  unfold ev
  fun_prop

lemma wrap_total {N : ℕ} (q : Fin N → ℝ) (p : ℕ → ℝ)
    (hf : Feasible c b T μ) (i : Bool) (a : ℝ)
    (h₁ : ∀ s, X s * ev N q (X s) = poly p i s)
    (h₂ : ∀ s, X s * ev N q (-X s) = poly p (!i) s) :
    (∫ x, |ev N q x| ∂wrap μ i a) ≤ Sep.total μ p := by
  have h := wrap_integral hf i a (ev_cts q).abs
  have hu (s x : ℝ) : X s * |x| = |X s * x| := by
    rw [abs_mul, abs_of_pos (Fold.pos s)]
  simp only [hu, h₁, h₂] at h
  refine (le_add_of_nonneg_right (mul_nonneg (measureReal_nonneg (μ := μ i) (s := {a}))
    (abs_nonneg (poly p i a)))).trans ?_
  rw [h]
  cases i <;> simp [Sep.total,add_comm]

/-- Test a possible single-atom discrepancy using an arbitrary finite heat polynomial.
The two compact intervals outside its gap need no sign assumption on the test. -/
lemma isolate (hf : Feasible c b T μ) (hg : Feasible c b T ν) (i : Bool)
    {a l u v t : ℝ} (hl : 0 < l) (hlv : l < v) (hva : v < a) (hat : a < t) (htu : t < u)
    (hμ : ∀ᵐ s ∂μ i, s ≠ a → s ≤ l ∨ u ≤ s)
    (hν : ∀ᵐ s ∂ν i, s ≠ a → s ≤ l ∨ u ≤ s)
    {D : ℝ} (hD : D ≠ 0) (he : D = ((ν i).real {a} - (μ i).real {a}) * X a)
    {p : ℕ → ℝ} (hp : (Function.support p).Finite) (h0 : p 0 = 0) :
    |D| * min |poly p i t| |poly p i v| ≤ Sep.total μ p + Sep.total ν p := by
  obtain ⟨N, hN, q, h₁, h₂⟩ := convert_poly hp h0 i
  have : IsFiniteMeasure (wrap μ i a) := wrap_finite hf i a
  have : IsFiniteMeasure (wrap ν i a) := wrap_finite hg i a
  have hw (r : Fin N → ℝ) : D * ev N r (X a) = (∫ s, ev N r s ∂wrap μ i a) -
      (∫ s, ev N r s ∂wrap ν i a) := by
    have h := (wrap_integral hf i a (ev_cts r)).trans
      ((matching hf hg i r).trans (wrap_integral hg i a (ev_cts r)).symm)
    rw [he, mul_assoc, sub_mul]
    linarith
  have hs : ∀ x ∈ (Icc (-1) (X u) ∪ Icc (X l) 1), x < X t ∨ X v < x := by
    rintro x (hx|hx)
    · exact Or.inl (hx.2.trans_lt (strict htu))
    · exact Or.inr ((strict hlv).trans_le hx.1)
  have hi := gap_ineq (isCompact_Icc.union isCompact_Icc) (wrap_support hf i hμ)
    (wrap_support hg i hν) hN (strict hat) (strict hva) hs hD hw q
  refine le_trans ?_ (hi.trans (add_le_add (wrap_total q p hf i a h₁ h₂)
    (wrap_total q p hg i a h₁ h₂)))
  have H (s : ℝ) (hs : 0 < s) : |poly p i s| ≤ |ev N q (X s)| := by
    rw [← h₁ s, abs_mul, abs_of_pos (Fold.pos s)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Fold.bound hs.le)
  exact mul_le_mul_of_nonneg_left (min_le_min (H t (((hl.trans hlv).trans hva).trans hat))
    (H v (hl.trans hlv))) (abs_nonneg _)

theorem unique_pair {q B : ℕ → ℝ} {S : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (hc : 0 < c) (hb : Tendsto b atTop (𝓝 0))
    (H : Sep.Family c T b B q S r) (hne : ∃ n, q n ≠ 0)
    (hf : Feasible c b T μ) (hg : Feasible c b T ν) : μ = ν := by
  have hZ {ρ : Bool → Measure ℝ} (hp : Feasible c b T ρ) (i : Bool) :
      ρ i {x | x ∈ Ioc 0 T ∧ poly q i x = 0}ᶜ = 0 := by
    have : ∀ j, IsFiniteMeasure (ρ j) := fun j => (hp.1 j).1
    exact H.support hb hp (fun j => no_mass_zero (terminal_law hc b hb H.pos hp j)) i
  funext i
  by_contra hne'
  obtain ⟨ha,hn⟩ := poly_analytic H.bound H.bd hne i
  obtain ⟨a, haT, hm⟩ := Uniq.differing ha hn (hZ hf i) (hZ hg i) hne'
  obtain ⟨l,u,v,t,hl,hlv,hva,hat,htu,hnt,hnv,hgap⟩ := Uniq.gap ha hn haT.1
  have hgaps {ρ : Bool → Measure ℝ} (hp : Feasible c b T ρ) :
      ∀ᵐ s ∂ρ i, s ≠ a → s ≤ l ∨ u ≤ s := by
    have he : ∀ᵐ s ∂ρ i, s ∈ Ioc 0 T ∧ poly q i s = 0 := ae_iff.mpr (hZ hp i)
    filter_upwards [he] with s hs
    exact fun hns => hgap s hns hs.2
  let D := ((ν i).real {a} - (μ i).real {a}) * X a
  have hD : D ≠ 0 := by
    have : IsFiniteMeasure (μ i) := (hf.1 i).1
    have : IsFiniteMeasure (ν i) := (hg.1 i).1
    apply mul_ne_zero (sub_ne_zero.mpr _) (Fold.pos a).ne'
    exact fun h => hm ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (measure_ne_top _ _)).mp h.symm)
  have h := (H.small hb hf).add (H.small hb hg)
  rw [add_zero] at h
  have hh (z : ℝ) (hz : 0 < z) :
      Tendsto (fun k => |poly (r k) i z|) atTop (𝓝 |poly q i z|) :=
    (H.poly_limit i hz tendsto_const_nhds).abs
  have hcvg := ((hh t (haT.1.trans hat)).min (hh v (hl.trans hlv))).const_mul |D|
  have hle := le_of_tendsto_of_tendsto' hcvg h fun k =>
    isolate hf hg i hl hlv hva hat htu (hgaps hf) (hgaps hg) hD rfl (H.test k).fin (H.test k).zero
  exact (mul_pos (abs_pos.mpr hD) (lt_min (abs_pos.mpr hnt) (abs_pos.mpr hnv))).not_ge hle

end HeatBoundary.Mesh
