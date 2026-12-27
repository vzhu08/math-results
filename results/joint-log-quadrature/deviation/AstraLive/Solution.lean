import AstraLive.Comparison

open MeasureTheory LogMoment.Deviation

theorem LogMoment.stratified_deviation
    (a N : ℕ) (x : ℕ → ℝ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145))
    (hx : ∀ i < N, (10 : ℝ) ^ (a + i) ≤ x i ∧ x i ≤ (10 : ℝ) ^ (a + i + 1)) :
    let A : ℝ := 1.320323631693739147855624220029111556865246720569466826638896846
    let phi := fun y : ℝ => y⁻¹ - (y^2)⁻¹ + Real.log y / y^3 - 1 / (4 * y * Real.sqrt y)
    let p := fun z : ℝ => ∫ u in Set.Icc (1 : ℝ) 2, (Real.log z + Real.log u)⁻¹
    let t := fun z : ℝ => A *
      ((∫ u in Set.Icc (1 : ℝ) 2, ((Real.log z + Real.log u)⁻¹)^2) +
       (phi (Real.log (2*z)) - phi (Real.log z)) / z)
    let spread := fun r : ℝ → ℝ =>
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (r (x i) - r (x j))^2
    let scores := fun (H : ℝ → ℝ) (β : ℝ) =>
      (spread (fun z => p z * H z), spread (fun z => t z * β * (H z)^2))
    let wins := fun s b : ℝ × ℝ => s.1 < b.1 ∧ s.2 < b.2
    let orig := scores (fun z => Real.log (1.469465*z)) (4.0156 / (Real.log 10)^2)
    let march := scores (fun z => Real.log (1.465416*z)) 0.75739
    let rev := scores (fun z => Real.log (1.470*z)) 0.75739
    let short := scores (fun z => Real.log z + 0.384) 0.75739
    let corr := scores (fun z => let h := Real.log z + 0.3863
                                 h - 0.052 / h) 0.75739
    wins short orig ∧ wins short rev ∧
    wins corr orig ∧ wins corr march ∧ wins corr rev := by
  have ha : 4 ≤ a := by omega
  have h0 := wins ha hx orig_valid short_valid (orig_short_tests a N hrange)
  have h1 := wins ha hx rev_valid short_valid (rev_short_tests a N hrange)
  have h2 := wins ha hx orig_valid corr_valid (orig_corr_tests a N hrange)
  have h3 := wins ha hx march_valid corr_valid (march_corr_tests a N hrange)
  have h4 := wins ha hx rev_valid corr_valid (rev_corr_tests a N hrange)
  simp only [spread, ratio, adjust, constantA, Bool.false_eq_true, ite_false, ite_true]
    at h0 h1 h2 h3 h4
  exact ⟨h0,h1,h2,h3,h4⟩
