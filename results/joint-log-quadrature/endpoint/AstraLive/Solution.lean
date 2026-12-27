import AstraLive.Atoms
import AstraLive.Balance
import AstraLive.Shape

open MeasureTheory

theorem LogMoment.endpoint_threshold (r : ℝ) (hr : 1 < r) :
    let H := fun q : ℝ => (1 + r) * q * Real.log q - q - q ^ r + 2
    ∃ R : ℝ,
      ((1 + Real.sqrt 2 ≤ r ∧ R = 1) ∨
       (r < 1 + Real.sqrt 2 ∧ 1 < R ∧ H R = 0 ∧
        ∀ x : ℝ, 1 < x → H x = 0 → x = R)) ∧
      (∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
        ∀ m : ℝ, 0 < m → (∀ᵐ q ∂μ, m ≤ q ∧ q ≤ R * m) →
        (∫ q, q ∂μ) + (∫ q, q ^ r ∂μ) = 2 →
        ∀ p : ℝ, 1 ≤ p → p ≤ r →
          (∫ q, q ∂μ) ≤ (∫ q, q ^ p ∂μ) ∧
          (∫ q, q ^ p ∂μ) ≤ (∫ q, q ^ r ∂μ)) ∧
      (∀ C : ℝ, R < C →
        ∃ u v w p : ℝ, 0 < u ∧ u < 1 ∧ 1 < v ∧ v < C * u ∧
          0 < w ∧ w < 1 ∧ 1 < p ∧ p < r ∧
          ((1-w)*u + w*v) + ((1-w)*u^r + w*v^r) = 2 ∧
          (1-w)*u^p + w*v^p < (1-w)*u + w*v) := by
  intro H
  obtain ⟨R, hR, hlow, hhigh⟩ := LogMoment.threshold_shape r hr
  have h1 : 1 ≤ R := hR.elim (fun h => h.2.ge) (fun h => h.2.1.le)
  refine ⟨R, hR, ?_, ?_⟩
  · intro μ hμ m hm hs hb p hp hpr
    exact LogMoment.balanced r R hr h1 hlow μ m hm hs hb p hp hpr
  · intro C hc
    obtain ⟨v, hv, hvc⟩ := exists_between hc
    have hv1 := h1.trans_lt hv
    obtain ⟨u, w, p, hu, hu1, hcu, hw, hw1, hp, hpr, hb, hlt⟩ :=
      LogMoment.two_atoms r C v hr hv1 hvc (hhigh v hv)
    exact ⟨u, v, w, p, hu, hu1, hv1, hcu, hw, hw1, hp, hpr, hb, hlt⟩
