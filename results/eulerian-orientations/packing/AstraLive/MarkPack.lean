import AstraLive.FirstPack

/-! After the first descent the child has the original caps. Apply the
uniform induction there and retain the initial packing multiplier. -/

noncomputable section
open scoped Classical Topology
open CircuitPorts PortLink Finset Real Filter
namespace PortScale

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem roll_back (n t l j R g ε X Y : ℝ) (hy : 0 < Y) (hx : 2*Y ≤ X) :
    exp ((n-R-l-g)/2-ε) ≤
    exp ((n+j-t-l)/2-11/X) * exp ((t-R-j-g)/2-ε+20/Y) := by
  have hX : 0 < X := by linarith
  have h : 11 / X ≤ 20 / Y := by
    rw [div_le_div_iff₀ hX hy]
    linarith
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

private theorem pack_bases : Tendsto (fun n => (base n:ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (show Tendsto base atTop atTop from ?_)
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^100)] with n hn
  by_contra h
  have le := Nat.pow_le_pow_left (by omega : base n + 1 ≤ k) 100
  exact ((bracket n).2.not_ge (le.trans hn))

/-- The initial length can be chosen uniformly throughout the window.
The rate parameter is fixed before increasing the order of the graph. -/
theorem marked_pack (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (e : Pairing (Port V r)) (A : ℕ), (base n)^2 ≤ A → A ≤ (base n)^10 →
        packMean e (base n) (2*A-1) *
          exp ((log n - log R - log (2*(A:ℝ)) - eulerMascheroniConstant)/2 - ε) ≤ Q e (R/n) := by
  let q := (2:ℝ)*r-1
  have hq : 3 ≤ q := by
    unfold q
    linarith [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have hd : q+1 = (2:ℝ)*r := sub_add_cancel _ _
  obtain ⟨C,hC⟩ := exponential
  have lim : Tendsto (fun X : ℕ => 28/(X:ℝ) + 2/log X) atTop (𝓝 0) := by
    have u : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := (28:ℝ))).div_atTop u).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_log_atTop.comp u))
  have ev : ∀ᶠ X : ℕ in atTop, 512^2 ≤ X ∧ q+1 ≤ X ∧
      28/(X:ℝ) + 2/log X ≤ ε ∧ C^2 ≤ X := by
    filter_upwards [eventually_ge_atTop (512^2:ℕ),eventually_ge_atTop (C^2),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (q+1)),
      lim.eventually_lt_const he] with X h c d l using ⟨h,d,l.le,c⟩
  obtain ⟨W,hw⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*(W:ℝ)^80)] with R hR hW
  have wide : ∀ X : ℕ, R ≤ 2*(X:ℝ)^80 → 512^2 ≤ X ∧ q+1 ≤ X ∧
      28/(X:ℝ) + 2/log X ≤ ε ∧ ∀ K n : ℕ, X ≤ K^2 → n ≤ 2*X^100 →
        (n:ℝ)*X ≤ 2^K := by
    intro X hx
    have le : W ≤ X := by
      by_contra! h
      exact (hW.trans_le hx).not_ge (by gcongr)
    obtain ⟨h,d,l,c⟩ := hw X le
    refine ⟨h,d,l,fun K n hk hn => hC X K n ?_ hk hn⟩
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (c.trans hk)
  filter_upwards [pack_bases.eventually (eventually_ge_atTop R)] with n hx
  intro V _ hc e A hA hA'
  subst n
  let X := base (Fintype.card V)
  change R ≤ (X:ℝ) at hx
  have x := hR.trans hx
  have hr' : R ≤ 2*(X:ℝ)^80 := by
    linarith only [hx,le_self_pow₀ x (by decide : 80 ≠ 0),hR]
  have h : R ≤ (X:ℝ)^64 := hx.trans (le_self_pow₀ x (by decide))
  obtain ⟨hX,hd',_,cut⟩ := wide X hr'
  have hx' : 512 ≤ X := by omega
  have hx0 : (512:ℝ) ≤ X := by exact_mod_cast hx'
  have hn : X^100 ≤ Fintype.card V := (bracket _).1
  have hn' : Fintype.card V ≤ 2*X^100 := upper _ hx'
  have hn0 : (1:ℝ) ≤ Fintype.card V :=
    (one_le_pow₀ x (n:=100)).trans (by exact_mod_cast hn)
  let u := R*(1+1/(X:ℝ)^10)/Fintype.card V
  refine le_trans ?_ (Q_antitone e (show R/Fintype.card V ≤ u by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (zero_le_one.trans hR) (le_add_of_nonneg_right (by positivity))))
  let t := X^80
  let Y := base t
  let v := R*(1+1/(Y:ℝ)^10)/(X:ℝ)^80
  have ht : t < Fintype.card V := lt_of_lt_of_le
    (pow_lt_pow_right₀ (by omega : 1 < X) (by decide : 80 < 100)) hn
  obtain ⟨hy,hxy,hxy',lo,hi,_⟩ := child X hX
  have yr : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y from le_trans (by decide : 1 ≤ 512) hy)
  have cy : t ≤ 2*Y^100 := upper t hy
  obtain ⟨hv,hrY,scale⟩ := rates X Y (Fintype.card V) R r hx0 yr
    (by exact_mod_cast hn) (by exact_mod_cast hi) (by exact_mod_cast cy)
    (Nat.cast_nonneg _) (by linarith) (by linarith) h
  have hsc : (Fintype.card V:ℝ)*u ≤ t*v*(1-r*v/2) := by
    unfold t
    rw [Nat.cast_pow]
    exact scale
  obtain ⟨G,hG,hsm⟩ := smoothing e u v t ht.le hv.le hsc
  rcases first_bound e X A hA hA' q R hx' hn hn' hq hd hd' hR Y hy hxy lo hi h
      (cut Y _ hxy' hn') G hG with large | small
  · refine le_trans ?_ large
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (pack_one e _ _ (by linarith)))
    have hlen : (1:ℝ) ≤ A := (one_le_pow₀ x (n:=2)).trans (by exact_mod_cast hA)
    have np : (0:ℝ) < Fintype.card V := by linarith
    refine (exp_le_exp.mpr ?_).trans (exp_log np).le
    linarith only [log_nonneg hR,log_nonneg hn0,log_nonneg (show (1:ℝ) ≤ 2*A by linarith),
      one_half_lt_eulerMascheroniConstant,he]
  let w := exp ((log ((X:ℝ)^80) - log R - log (2*(Y:ℝ)^10) - eulerMascheroniConstant)/2 - ε + 20/Y)
  have hw : 0 < w := exp_pos _
  have hi' (D : Finset V) (hD : D ∈ (univ : Finset V).powersetCard t)
      (o : State {v // v ∉ D} r) :
      packMean (G D o) Y (2*Y^10-1) * w ≤ Q (G D o) v := by
    have hc : Fintype.card (↥D) = t := by rw [Fintype.card_coe,(mem_powersetCard.mp hD).2]
    have h₀ := descend (G D o) q ε R hq hd hR wide (by rw [hc]; exact hrY)
    rw [hc] at h₀
    dsimp only at h₀
    rw [show (t:ℝ) = (X:ℝ)^80 by simp [t]] at h₀
    exact h₀
  have tele := roll_back (log (Fintype.card V)) (log ((X:ℝ)^80)) (log (2*(A:ℝ)))
    (log (2*(Y:ℝ)^10)) (log R) eulerMascheroniConstant ε X Y (by linarith)
    (by exact_mod_cast hxy)
  refine le_trans (mul_le_mul_of_nonneg_left tele
    (zero_le_one.trans (pack_one e _ _ (by linarith)))) ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right small hw.le) ?_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos ht.le) : (0:ℝ) <
    Nat.choose (Fintype.card V) t)).mpr
  rw [mul_comm (Q e u)]
  refine le_trans ?_ hsm
  rw [sum_mul]
  apply sum_le_sum
  intro D hD
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro o _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi' D hD o) (by positivity)
end PortScale
