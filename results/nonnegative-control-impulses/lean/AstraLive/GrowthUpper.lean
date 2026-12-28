import AstraLive.GrowthAll
import AstraLive.GrowthRough
import AstraLive.GrowthExpand
import AstraLive.GrowthPeriod
import AstraLive.GrowthCover

namespace NonnegativeControl
open Set OscMatrix

theorem growth_upper {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Fin n → ℝ, cyclicCol A B →
      ∀ (x y : Fin n → ℝ) (T : ℝ), 0 < T → (∃ μ, reaches A B x y T μ) →
        (IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ} T ∨
          IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ ∧ regularInput S μ} T) →
        ∃ D : Finset ℝ,
          ((↑D : Set ℝ) ⊆ Icc 0 T ∧ ∀ μ, reaches A B x y T μ → μ (↑D : Set ℝ)ᶜ = 0) ∧
          2 * (D.card : ℝ) ≤ (n:ℝ) + 1 + band A * T / Real.pi ∧
          (D.card : ℝ) ≤ width A * T / (2 * Real.pi) + C := by
  have hw := (width_info A).1
  by_cases hper : periodicFlow A
  · obtain ⟨P,hP,he⟩ := hper
    refine ⟨(n:ℝ)+1+|band A| * (2*P)/Real.pi, by positivity, ?_⟩
    intro B hb x y T ht hm hi
    obtain ⟨p,D,hp,hd,hcov⟩ := growth_cover hn A B hb x y T ht hi
    have hT := growth_period hP he hm hi
    have h := growth_rough hn hb p hp le_rfl ht le_rfl D hd
    rw [sub_zero] at h
    refine ⟨D,⟨fun _ h => (hd _ h).1,hcov⟩,h,?_⟩
    have h₁ := mul_le_mul (le_abs_self (band A)) hT ht.le (abs_nonneg _)
    linarith [div_le_div_of_nonneg_right h₁ Real.pi_pos.le,
      show 0 ≤ width A*T/(2*Real.pi) by positivity, show 0 ≤ (D.card:ℝ) by positivity]
  obtain ⟨S,hS,_,hx⟩ := growth_expand hn A
  have hwidth : ∀ w ∈ S, w.im = 0 → ∀ z ∈ S, w.re = z.re → 0 ≤ z.im → z.im ≤ width A :=
    fun w h₁ hw₁ z h₂ => width_match hper (hS w h₁) hw₁ (hS z h₂)
  obtain ⟨C,hC,hc⟩ := growth_all S n hw hwidth |band A| (((n:ℝ)+1)*Real.pi)
    (abs_nonneg _) (by positivity)
  refine ⟨C/(2*Real.pi),by positivity,?_⟩
  intro B hb x y T ht _ hi
  obtain ⟨p,D,hp,hd,hcov⟩ := growth_cover hn A B hb x y T ht hi
  have h := growth_rough hn hb p hp le_rfl ht le_rfl D hd
  rw [sub_zero] at h
  refine ⟨D,⟨fun _ h => (hd _ h).1,hcov⟩,h,?_⟩
  obtain ⟨P,hdeg,hf⟩ := hx B p
  let f := fun t => p (ray A B t)
  have ha : AnalyticOnNhd ℝ f univ := fun t h => (p.analyticAt _).comp (flow_analytic A B t h)
  have hne : ∃ t, f t ≠ 0 := by
    by_contra! he
    exact hp.1 ((matrix_facts hn A B hb).2.1 p he)
  rw [← add_div,le_div_iff₀ (by positivity : 0 < 2*Real.pi),mul_comm]
  refine hc P hdeg f hf ha hne T ht hp.2 ?_ D hd
  intro a b ha' hab hbt E hE
  have hh := growth_rough hn hb p hp ha' hab hbt E hE
  rw [← sub_le_iff_le_add',le_div_iff₀ Real.pi_pos] at hh
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (band A)) (sub_nonneg.mpr hab.le)]

end NonnegativeControl
