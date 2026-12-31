import AstraLive.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace Sharp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable (F : X → Set Y) (x₀ : X) (y₀ : Y)

theorem lower (h₀ : y₀ ∈ F x₀)
    (hc : ∃ d : ℝ, 0 < d ∧ IsClosed {p : X × Y |
      dist p.1 x₀ ≤ d ∧ dist p.2 y₀ ≤ d ∧ p.2 ∈ F p.1})
    (ρ : ℝ) (hρ : 0 < ρ) (h : Rate F x₀ y₀ 0 ρ)
    (f : X → Y) (hf : f x₀ = 0) (l : ℝ) (hl : 0 ≤ l)
    (hlip : ∃ d : ℝ, 0 < d ∧ ∀ x z : X, dist x x₀ < d → dist z x₀ < d →
      dist (f x) (f z) ≤ l * dist x z)
    (a : ℝ) (ha : 0 < a) (has : a < ρ - l) : Lift F x₀ y₀ f a := by
  obtain ⟨α, hαl, hαρ⟩ := exists_between (show a + l < ρ by linarith only [has])
  have hα : 0 < α := by linarith only [ha, hl, hαl]
  let q := (α - a) / α
  have hq : 0 < q := div_pos (by linarith only [hαl, hl]) hα
  have hq1 : q < 1 := (div_lt_iff₀ hα).mpr (by linarith only [ha])
  have hmul : α * q = α - a := mul_div_cancel₀ _ hα.ne'
  have hrate : α * (1 - q) = a := by linarith only [hmul]
  have hdec : l * (1 - q) < a * q := by
    calc
      _ < α * q * (1 - q) := mul_lt_mul_of_pos_right
        (by linarith only [hmul, hαl]) (sub_pos.mpr hq1)
      _ = α * (1 - q) * q := by ring
      _ = _ := by rw [hrate]
  obtain ⟨c, hcpos, hclosed⟩ := hc
  obtain ⟨d, hd, hL⟩ := hlip
  obtain ⟨e, he, hreg⟩ := h.1 α hα hαρ
  let D := min c (min d e)
  have hD : 0 < D := lt_min hcpos (lt_min hd he)
  have hDc : D ≤ c := min_le_left _ _
  have hDd : D ≤ d := le_trans (min_le_right _ _) (min_le_left _ _)
  have hDe : D ≤ e := le_trans (min_le_right _ _) (min_le_right _ _)
  let ε := D / (2*l + 3)
  have hden : 0 < 2*l + 3 := by linarith only [hl]
  have hε : 0 < ε := div_pos hD hden
  have heq : ε * (2*l + 3) = D := div_mul_cancel₀ _ hden.ne'
  have hεx : 2 * ε < D := by linarith only [mul_nonneg hl hε.le, heq, hε]
  have hεy : l * (2 * ε) + ε < D := by linarith only [hε, heq]
  have hnear (u : X) (hu : dist u x₀ < 2 * ε) (b : Y) (hb : dist b y₀ < ε) :
      dist (b - f u) y₀ < D := by
    have hfu := hL u x₀ (hu.trans_le (hεx.le.trans hDd)) (by simpa using hd)
    rw [hf] at hfu
    have huv : dist (b - f u) b = dist (f u) 0 := by
      simpa using dist_sub_left b (f u) 0
    calc
      _ ≤ dist (b - f u) b + dist b y₀ := dist_triangle _ _ _
      _ ≤ l * (2 * ε) + ε := by
        rw [huv]
        exact add_le_add (hfu.trans (mul_le_mul_of_nonneg_left hu.le hl)) hb.le
      _ < D := hεy
  have hsmall (x : X) (b : Y) (hx : dist x x₀ < ε) (hb : dist b y₀ < ε)
      (y : Y) (hy : y ∈ F x) (s : ℝ) (hs : 0 < s) (hsε : s ≤ ε)
      (hyb : dist (b - f x) y < a * s) : ∃ z : X, dist z x ≤ s ∧ b - f z ∈ F z := by
    let r : ℕ → ℝ := fun n => s * q ^ n
    have hr : ∀ n, 0 < r n := fun n => mul_pos hs (pow_pos hq n)
    have hrnext (n : ℕ) : r (n + 1) = q * r n := by
      dsimp [r]
      rw [pow_succ]
      ring
    let S := fun n => {p : X × Y // dist p.1 x + r n ≤ s ∧ p.2 ∈ F p.1 ∧
      dist (b - f p.1) p.2 < a * r n}
    have hbound (n : ℕ) (p : S n) : dist p.val.1 x ≤ s :=
      (le_add_of_nonneg_right (hr n).le).trans p.property.1
    have hbase (n : ℕ) (p : S n) : dist p.val.1 x₀ < 2 * ε :=
      (dist_triangle _ x x₀).trans_lt (by linarith only [hbound n p, hx, hsε])
    have hstep (n : ℕ) (p : S n) : ∃ w : S (n + 1),
        dist p.val.1 w.val.1 ≤ (1 - q) * r n ∧ w.val.2 = b - f p.val.1 := by
      have hu := hbase n p
      have htarget := hnear _ hu b hb
      have hdist : dist (b - f p.val.1) (p.val.2 + (0 : X → Y) p.val.1) <
          α * ((1 - q) * r n) := by
        have hm : α * ((1 - q) * r n) = a * r n := by rw [← mul_assoc, hrate]
        simpa only [hm, Pi.zero_apply, add_zero] using p.property.2.2
      obtain ⟨z, hz, hmem⟩ := hreg p.val.1 (b - f p.val.1)
        ((hu.trans hεx).trans_le hDe) (htarget.trans_le hDe) p.val.2 p.property.2.1
        ((1 - q) * r n) (mul_pos (sub_pos.mpr hq1) (hr n)) hdist
      have hzx : dist z x + r (n + 1) ≤ s := by
        rw [hrnext]
        linarith only [dist_triangle z p.val.1 x, hz, p.property.1]
      have hzx₀ : dist z x₀ < 2 * ε := by
        linarith only [dist_triangle z x x₀, hr (n+1), hzx, hx, hsε]
      have hnew : dist (b - f z) (b - f p.val.1) < a * r (n + 1) := by
        rw [dist_sub_left, hrnext]
        calc
          _ ≤ l * dist z p.val.1 := hL z _ ((hzx₀.trans hεx).trans_le hDd)
            ((hu.trans hεx).trans_le hDd)
          _ ≤ l * ((1 - q) * r n) := mul_le_mul_of_nonneg_left hz.le hl
          _ < a * (q * r n) := by
            rw [← mul_assoc l (1 - q) (r n), ← mul_assoc a q (r n)]
            exact mul_lt_mul_of_pos_right hdec (hr n)
      refine ⟨⟨(z, b - f p.val.1), hzx, ?_, hnew⟩, ?_, rfl⟩
      · simpa using hmem
      · exact (dist_comm _ z).le.trans hz.le
    let first : S 0 := ⟨(x, y), by simpa [r], hy, by simpa [r] using hyb⟩
    let seq : ∀ n : ℕ, S n := Nat.rec (motive := S) first (fun n p => (hstep n p).choose)
    let u : ℕ → X := fun n => (seq n).val.1
    have hsucc (n : ℕ) : dist (u n) (u (n + 1)) ≤ (1 - q) * r n ∧
        (seq (n + 1)).val.2 = b - f (u n) := (hstep n (seq n)).choose_spec
    have hu (n : ℕ) : dist (u n) x₀ < 2 * ε := hbase n (seq n)
    have hC : CauchySeq u := by
      apply cauchySeq_of_le_geometric q ((1 - q) * s) hq1
      intro n
      rw [mul_assoc]
      exact (hsucc n).1
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
    have hzx : dist z x ≤ s := le_of_tendsto (hz.dist tendsto_const_nhds)
      (Filter.Eventually.of_forall fun n => hbound n (seq n))
    have hz₀ : dist z x₀ < 2 * ε :=
      (dist_triangle _ x _).trans_lt (by linarith only [hzx, hx, hsε])
    have hfu : Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f z)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have ht := (tendsto_iff_dist_tendsto_zero.mp hz).const_mul l
      rw [mul_zero] at ht
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun n => hL (u n) z (((hu n).trans hεx).trans_le hDd)
          ((hz₀.trans hεx).trans_le hDd)) ht
    have hpair : Filter.Tendsto (fun n => (u (n + 1), b - f (u n)))
        Filter.atTop (nhds (z, b - f z)) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hz).prodMk_nhds (tendsto_const_nhds.sub hfu)
    refine ⟨z, hzx, ?_⟩
    have hgraph := hclosed.mem_of_tendsto hpair (Filter.Eventually.of_forall (fun n => by
      refine ⟨(((hu (n+1)).trans hεx).le.trans hDc), (hnear _ (hu n) b hb).le.trans hDc, ?_⟩
      change b - f (u n) ∈ F (u (n+1))
      rw [← (hsucc n).2]
      exact (seq (n+1)).property.2.1))
    exact hgraph.2.2
  have hhalf := half_pos hε
  refine ⟨min (ε / 2) (a * (ε / 2)), lt_min hhalf (mul_pos ha hhalf), ?_⟩
  intro x b hx hb y hy R hR hres
  have hxhalf := lt_of_lt_of_le hx (min_le_left _ _)
  have hbhalf := lt_of_lt_of_le hb (min_le_left _ _)
  have hbe := hbhalf.trans (half_lt_self hε)
  by_cases hRe : R ≤ ε
  · rw [← dist_sub_eq_dist_add_left] at hres
    have hless : dist (b - f x) y / a < R :=
      (div_lt_iff₀ ha).mpr (by rwa [mul_comm])
    obtain ⟨s, hs, hsR⟩ := exists_between hless
    have hs₀ : 0 < s := lt_of_le_of_lt (div_nonneg dist_nonneg ha.le) hs
    have hsb : dist (b - f x) y < a * s := by
      rw [mul_comm]
      exact (div_lt_iff₀ ha).mp hs
    obtain ⟨z, hz, hmem⟩ := hsmall x b (hxhalf.trans (half_lt_self hε)) hbe
      y hy s hs₀ (hsR.le.trans hRe) hsb
    exact ⟨z, hz.trans_lt hsR, hmem⟩
  · have hbase : dist (b - f x₀) y₀ < a * (ε / 2) := by
      rw [hf, sub_zero]
      exact hb.trans_le (min_le_right _ _)
    obtain ⟨z, hz, hmem⟩ := hsmall x₀ b (by simpa using hε) hbe
      y₀ h₀ (ε / 2) hhalf (half_lt_self hε).le hbase
    refine ⟨z, (dist_triangle z x₀ x).trans_lt ?_, hmem⟩
    rw [dist_comm x₀ x]
    linarith only [hz, hxhalf, hRe]

end Sharp
