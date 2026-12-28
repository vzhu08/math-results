import AstraLive.GrowthPositive
import AstraLive.GrowthPoly
import AstraLive.GrowthFocus

namespace NonnegativeControl
open Set Polynomial

theorem wt_pos_of_far {R : ℝ} (hR : 0 < R) {P : ℂ → Polynomial ℂ} {z : ℂ}
    (hz : P z ≠ 0) {x : ℝ} (hx : ∀ v ∈ (P z).roots, R ≤ |x-v.re|) : 0 < weightAt P z x := by
  refine mul_pos (Real.exp_pos _) (norm_pos_iff.mpr ?_)
  intro h
  have hh := hx x ((mem_roots hz).mpr h)
  simp at hh
  exact hR.not_ge hh

theorem growth_anchor (S : Finset ℂ) (n : ℕ) :
    ∃ H K R : ℝ, 0 < H ∧ 0 < K ∧ 0 < R ∧ ∀ P : ℂ → Polynomial ℂ,
      (∀ z ∈ S, (P z).natDegree ≤ n) →
      ∀ f : ℝ → ℝ, (∀ t : ℝ, (f t : ℂ) = ∑ z ∈ S, Complex.exp (z*t) * (P z).eval (t:ℂ)) →
      (∃ t, f t ≠ 0) → ∀ x : ℝ, (∀ s ∈ Icc 0 H, 0 ≤ f (x+s)) →
      (∀ z ∈ S, ∀ v ∈ (P z).roots, R ≤ |x-v.re|) →
      ∃ w ∈ S, w.im = 0 ∧ 0 < weightAt P w x ∧ ∀ z ∈ S, weightAt P z x ≤ K * weightAt P w x := by
  classical
  obtain ⟨H,K,hH,hK,hpos⟩ := growth_positive S n
  obtain ⟨R,hR,hr⟩ := growth_taylor n one_pos
  let J := S.filter (fun w => w.im = 0)
  let B := K * ((J.card:ℝ)+1) * ((n:ℝ)+1)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨H,B,R,hH,hb,hR,?_⟩
  intro P hd f hf hn x hx hfar
  obtain ⟨t,ht⟩ := hn
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ S, P z ≠ 0 := by
    by_contra! h
    apply ht
    apply Complex.ofReal_eq_zero.mp
    rw [hf]
    exact Finset.sum_eq_zero fun w hw => by simp [h w hw]
  have hzx := wt_pos_of_far hR hz' (hfar z hz)
  have h := hpos P hd f hf x hx
  have hj : J.Nonempty := by
    by_contra he
    have hem : S.filter (fun w => w.im = 0) = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    exact hzx.not_ge (by simpa only [weightAt,hem,Finset.sum_empty,mul_zero] using h z hz)
  obtain ⟨w,hw,hw'⟩ := J.exists_max_image (fun u => weightAt P u x) hj
  have hall (u) (hu : u ∈ S) : weightAt P u x ≤ B * weightAt P w x := by
    apply (h u hu).trans
    calc
      _ ≤ K * ∑ _v ∈ J, (((n:ℝ)+1) * weightAt P w x) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hK.le
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).1
        have hcoeff (i : ℕ) :
            ‖(taylor (x:ℂ) (P v)).coeff i‖ ≤ ‖(P v).eval (x:ℂ)‖ := by
          cases i with
          | zero => simp [taylor_coeff_zero]
          | succ j => simpa using hr (P v) (hd v hv') x (hfar v hv') _ (Nat.succ_pos j)
        apply le_trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => hcoeff i)) (Real.exp_pos _).le)
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hw' v hv) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        unfold B
        nlinarith [mul_nonneg hK.le (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (wt_nn P w x))]
  obtain ⟨hws,hwi⟩ := Finset.mem_filter.mp hw
  exact ⟨w,hws,hwi,pos_of_mul_pos_right (hzx.trans_le (hall z hz)) hb.le,hall⟩

end NonnegativeControl
