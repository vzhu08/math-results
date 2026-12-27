import AstraLive.Envelope
import AstraLive.Expansion
import AstraLive.Integrate
import AstraLive.Taylor

open MeasureTheory

theorem LogMoment.interval_asymptotic (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let t := if b ≤ (1 + Real.sqrt 2) * a then
        (a ^ 2 + b ^ 2) / (2 * (a + b))
      else b * (Real.sqrt 2 - 1)
    let k := if b ≤ (1 + Real.sqrt 2) * a then a else t
    let F := b ^ 2 / 2 - t * b
    a ≤ k ∧ k < b ∧ 0 < F ∧
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
      ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ε → (∀ᵐ z ∂μ, |z| ≤ ρ) → (∫ z, z ∂μ) = 0 →
        let s := ∫ z, z ^ 2 ∂μ
        let d := 1 - (1 / 2 + t) * s
        let M := fun y p : ℝ => ∫ z, (y / (1 + z)) ^ p ∂μ
        0 < d ∧
        (∀ p : ℝ, a ≤ p → p ≤ b → |M d p - 1| ≤ (F + C * ρ) * s) ∧
        (∀ y : ℝ, 0 < y → (F - C * ρ) * s ≤ max |M y k - 1| |M y b - 1|) := by
  intro t k F
  obtain ⟨hak, hkb, hF, hk, hmax⟩ := LogMoment.envelope a b ha hab
  have hb := ha.trans hab
  obtain ⟨D, hD, ht⟩ := LogMoment.power_taylor b hb
  let c := 1/2 + t
  let C := LogMoment.errorBound b c D
  let ε := min (1/2 : ℝ) (1/(2*(|c|+1)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨hak, hkb, hF, C, ε, LogMoment.errorBound_pos hb hD c, he, he', ?_⟩
  intro μ hμ ρ hr heρ hsupp hmean s d M
  have hρ : ρ ≤ 1/2 := heρ.trans (min_le_left _ _)
  obtain ⟨_, _, hs, hsρ⟩ := LogMoment.square_bounds hsupp
  obtain ⟨hle, hu⟩ := LogMoment.shift_small (c := c) hr hρ
    (heρ.trans (min_le_right _ _)) hs hsρ
  have hd : 0 < d := by
    change 0 < 1-c*(∫ z, z^2 ∂μ)
    linarith only [(abs_le.mp hu).1]
  have hest (p : ℝ) (hp : a ≤ p) (hpb : p ≤ b) :
      |M d p - 1 - (p^2/2 - t*p)*s| ≤ C * ρ * s := by
    have hp0 := ha.trans_le hp
    have hpt : |p| ≤ b := by rwa [abs_of_pos hp0]
    have hnt : |-p| ≤ b := by rwa [abs_neg]
    have hA := LogMoment.expand_integral hρ hsupp hmean hp0 hD (fun z => ht (-p) z hnt)
    have h := LogMoment.product_error hp0 hpb hD hρ hs hle hu (fun z => ht p z hpt) hA
    rw [show c-1/2 = t by dsimp [c]; ring] at h
    unfold M
    rw [LogMoment.scale_integral hρ hsupp hd]
    exact h
  refine ⟨hd, ?_, ?_⟩
  · intro p hp hpb
    have he := hest p hp hpb
    have hq : |p^2/2 - t*p| ≤ F := hmax p hp hpb
    have hq' : |(p^2/2 - t*p)*s| ≤ F*s := by
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right hq hs
    rw [abs_le]
    constructor <;>
      linarith only [(abs_le.mp he).1, (abs_le.mp he).2, (abs_le.mp hq').1, (abs_le.mp hq').2]
  · intro y hy
    rcases le_total y d with h | h
    · have he := hest k hak hkb.le
      rw [show k^2/2 - t*k = -F from hk] at he
      have hm : M y k ≤ M d k := LogMoment.scale_mono hρ hsupp (ha.trans_le hak) hy h
      apply le_trans _ (le_max_left _ _)
      linarith only [(abs_le.mp he).2, hm, neg_le_abs (M y k - 1)]
    · have he := hest b hab.le le_rfl
      change |M d b - 1 - F*s| ≤ C * ρ * s at he
      have hm : M d b ≤ M y b := LogMoment.scale_mono hρ hsupp hb hd h
      apply le_trans _ (le_max_right _ _)
      linarith only [(abs_le.mp he).1, hm, le_abs_self (M y b - 1)]
