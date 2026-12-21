import AstraLive.Recover
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section
open Filter Topology
namespace VertexSample.Recover
open TransferAux

variable {a b : ℕ → Dist} {r : ℕ} {p : ℝ}

/-- A short inverse step works uniformly on each bounded-order class.
Only the two tails cost anything beyond the sampled discrepancy. -/
theorem short (hp : 0 < p) (hp' : p ≤ 1) (hpr : (p⁻¹)^r < 2)
    (ha : ∀ n, Law (a n)) (hb : ∀ n, Law (b n))
    (hra : ∀ n, Ranked r (a n)) (hrb : ∀ n, Ranked r (b n))
    (h : Near (fun n => sample p (a n)) (fun n => sample p (b n))) : Near a b := by
  intro C hC ε he
  have h3 : 0 < ε / 3 := by linarith
  obtain ⟨m,N,hN⟩ := input_tight hp hp' ha hb hra hrb h _ (div_pos h3 hC)
  obtain ⟨D,hD,hrow⟩ := scaled_row hC m p⁻¹ (one_le_inv₀ hp |>.mpr hp') hpr
  obtain ⟨L,hL⟩ := h D hD _ h3
  refine ⟨max N L, ?_⟩
  intro i hi j hj f hf hu
  have ai := (hN i (le_trans (le_max_left _ _) hi)).1
  have bj := (hN j (le_trans (le_max_left _ _) hj)).2
  have ca : |a i f - a i (cut m f)| ≤ ε / 3 := (cut_cost (ha i) m hf hu).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hC).mp ai)
  have cb : |b j f - b j (cut m f)| ≤ ε / 3 := (cut_cost (hb j) m hf hu).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hC).mp bj)
  have inv : InvTest (fun G => K p⁻¹ (cut m f) (trim r G)) := by
    intro σ G
    simp only [trim_inv, K_inv p⁻¹ (cut_bdd m hf hu).1 σ]
  have row := hL i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
    _ inv (hrow f hu)
  simp only [undo hp m hf hu (hra i), undo hp m hf hu (hrb j)] at row
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp ca, abs_le.mp cb, abs_le.mp row])

theorem factor (r : ℕ) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ (q⁻¹)^r < 2 := by
  have h : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), x ^ r < 2 :=
    ((continuousAt_id.pow r).eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  have right : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ), 1 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,h₂⟩ := (right.and h).exists
  have h1 : 1 < x := hx
  exact ⟨x⁻¹, inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1,
    by rwa [inv_inv]⟩

theorem chain (ha : ∀ n, Law (a n)) (hb : ∀ n, Law (b n))
    (hra : ∀ n, Ranked r (a n)) (hrb : ∀ n, Ranked r (b n))
    (hp : 0 < p) (hp' : p ≤ 1)
    (h : Near (fun n => sample p (a n)) (fun n => sample p (b n))) : Near a b := by
  obtain ⟨q,hq,hq',hr⟩ := factor r
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hp hq'
  induction k generalizing p with
  | zero => simp only [pow_zero] at hk; exact (not_lt_of_ge hp' hk).elim
  | succ k ih =>
    by_cases hsmall : q ≤ p
    · exact short hp hp' ((pow_le_pow_left₀ (inv_pos.mpr hp).le
        (inv_anti₀ hq hsmall) r).trans_lt hr)
        ha hb hra hrb h
    have hpq := div_pos hp hq
    have hpq' : p/q ≤ 1 := (div_le_one hq).mpr (le_of_not_ge hsmall)
    rw [pow_succ] at hk
    apply ih hpq hpq' _ ((lt_div_iff₀ hq).mpr hk)
    apply short hq hq'.le hr
      (fun n => sample_law hpq hpq' (ha n)) (fun n => sample_law hpq hpq' (hb n))
      (fun n => sample_rank (hra n) hpq hpq') (fun n => sample_rank (hrb n) hpq hpq')
    have eq (μ : Dist) : sample q (sample (p/q) μ) = sample p μ := by
      funext f
      change μ (K (p/q) (K q f)) = μ (K p f)
      congr 1
      funext G
      rw [K_comp, div_mul_cancel₀ _ hq.ne']
    simpa only [eq] using h

end VertexSample.Recover
