import AstraLive.Recover
import AstraLive.Threshold
import AstraLive.Balance
import AstraLive.Comparison

open Finset Filter Real Topology RangeTest
namespace SparseHits

theorem truncation (s : ℕ → Sample) (R : ℕ) (M t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ n, ∀ i ∈ (s n).I, ((s n).B i).card ≤ R)
    (hm : ∀ n, (s n).mean (s n).I ≤ M)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hq : ∀ n, ∀ i ∈ (s n).I, (s n).q i ≤ δ n) :
    (∀ k, Tendsto (fun n => (s n).pmf k) atTop (𝓝 (poi t k))) ↔
    Tendsto (fun z : ℕ × ℕ =>
      let g := s z.2
      let J := g.keep z.1
      |g.mean J - t| + |g.var J - t| + g.bad J) iter (𝓝 0) := by
  let g (z : ℕ × ℕ) := s z.2
  let J (z : ℕ × ℕ) := (g z).keep z.1
  let m (z : ℕ × ℕ) := (g z).mean (J z)
  let v (z : ℕ × ℕ) := (g z).var (J z)
  let b (z : ℕ × ℕ) := (g z).bad (J z)
  let d (z : ℕ × ℕ) := δ z.2
  let P (z : ℕ × ℕ) := (g z).mass (J z)
  let D (z : ℕ × ℕ) := (g z).discarded z.1
  have hd : Tendsto d iter (𝓝 0) := lift_iter.mpr hδ
  have ok : ∀ᶠ z in iter, d z < 1 := hd.eventually (gt_mem_nhds zero_lt_one)
  have hj (z) : J z ⊆ (g z).I := filter_subset _ _
  have bal (z) (hz : d z < 1) := balance (g z).toGates (J z) (hj z) (d z) hz
    (fun i hi => hq _ i (hj z hi))
  have cp (z : ℕ × ℕ) := comparison (g z) z.1
  have nn (z) : 0 ≤ b z := (cp z).1
  have th (z : ℕ × ℕ) := threshold (g z).toGates R z.1 (hr z.2)
  have del : Tendsto D iter (𝓝 0) := by
    have hL : Tendsto (fun z : ℕ × ℕ => (z.1:ℝ)) iter atTop := by
      apply tendsto_natCast_atTop_atTop.comp
      exact tendsto_atTop.mpr fun k => eventually_curry_iff.mpr
        ((eventually_ge_atTop k).mono fun _ h => Eventually.of_forall fun _ => h)
    apply squeeze_zero' (Eventually.of_forall fun z => (cp z).2.1) _
      (hL.const_div_atTop ((2:ℝ)^R*M))
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with z hz
    apply (le_div_iff₀ hz).mpr
    rw [mul_comm]
    exact (th z).1.trans (mul_le_mul_of_nonneg_left (hm _) (by positivity))
  change (∀ k, Tendsto (fun n => (s n).pmf k) atTop (𝓝 (poi t k))) ↔
    Tendsto (fun z => |m z - t| + |v z - t| + b z) iter (𝓝 0)
  constructor
  · intro conv
    let C (L : ℕ) := 8 * (M * (M + (2:ℝ)^(2*R) * L)^2)
    have cost (z : ℕ × ℕ) : 8 * (g z).moment (J z) 3 ≤ C z.1 := by
      have h0 : 0 ≤ (g z).mean (g z).I := sum_nonneg fun i _ => prob_nn (g z).lo _
      have hM : (g z).mean (g z).I ≤ M := hm z.2
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (th z).2.trans (mul_le_mul hM (pow_le_pow_left₀
        (by positivity) (add_le_add_left hM _) _) (sq_nonneg _) (h0.trans hM))
    have lim0 : Tendsto (fun z => (g z).pmf 0 + D z) iter (𝓝 (exp (-t))) := by
      simpa only [poi,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,add_zero]
        using (lift_iter.mpr (conv 0)).add del
    apply recover m b v d t hd nn _ _ _ _ lim0
    · exact ok.mono fun z hz => (bal z hz).1.trans (cp z).2.2.1
    · refine upper_clip 1 conv (fun K => (clip_moments ht K).1) _ C fun z K hK => ?_
      exact ((cp z).2.2.2.2.2 K hK).1.trans
        (add_le_add_right (div_le_div_of_nonneg_right (cost z) (by positivity)) _)
    · refine upper_clip 2 conv (fun K => (clip_moments ht K).2) _ C fun z K hK => ?_
      change (g z).moment (J z) 2 - (m z)^2 + (m z)^2 ≤ _
      rw [sub_add_cancel]
      exact ((cp z).2.2.2.2.2 K hK).2.trans
        (add_le_add_right (div_le_div_of_nonneg_right (cost z) (by positivity)) _)
    · exact ok.mono fun z hz => (bal z hz).2.1
  · intro test
    have lm : Tendsto m iter (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
        fun z => by rw [Real.norm_eq_abs]; linarith [nn z,abs_nonneg (v z-t)]) test
    have lv : Tendsto v iter (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
        fun z => by rw [Real.norm_eq_abs]; linarith [nn z,abs_nonneg (m z-t)]) test
    have lb : Tendsto b iter (𝓝 0) := squeeze_zero' (Eventually.of_forall nn)
      (Eventually.of_forall fun z => le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))) test
    have pos : ∀ z k, 0 ≤ P z k := fun z k =>
      avg_nn (g z).lo (g z).hi (fun x => by split <;> simp)
    have hp := transfer P m v d ht lm lv hd pos (fun z => (cp z).2.2.2.2.1)
      (ok.mono fun z hz => ⟨(bal z hz).1,(bal z hz).2.2⟩)
    intro k
    apply lift_iter.mp
    have err := lb.add del
    rw [add_zero] at err
    have small : Tendsto (fun z => P z k - (g z).pmf k) iter (𝓝 0) :=
      small_abs (Eventually.of_forall fun z => (cp z).2.2.2.1 k) err
    have fin := (hp k).sub small
    rw [sub_zero] at fin
    exact fin.congr' (Eventually.of_forall fun z => sub_sub_cancel _ _)

end SparseHits
