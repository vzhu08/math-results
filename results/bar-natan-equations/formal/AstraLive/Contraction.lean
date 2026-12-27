import AstraLive.SeriesBase

import Mathlib.Tactic.Ring

open MvPowerSeries
noncomputable section
namespace BarNatan


/-- Multiplication by a series with vanishing constant term raises order. -/
private lemma order_step {a b g : R} {n : ℕ} (hg : cc g = 0)
    (h : (n : ℕ∞) ≤ (a - b).order) :
    ((n+1 : ℕ) : ℕ∞) ≤ ((a - b) * g).order := by
  have hg' : 1 ≤ g.order := by
    apply MvPowerSeries.le_order
    intro d hd
    have hdeg : d.degree < 1 := by exact_mod_cast hd
    have hd0 : d = 0 := by
      apply Finsupp.ext
      intro i
      change d i = 0
      by_contra hi
      have hle : d i ≤ d.degree := by
        change d i ≤ ∑ t ∈ d.support, d t
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
      omega
    rw [hd0,coeff_zero_eq_constantCoeff_apply]
    exact hg
  rw [Nat.cast_succ]
  exact (add_le_add h hg').trans MvPowerSeries.order_mul_ge

private lemma stable_coeff {a b : R} {n : ℕ} (h : (n : ℕ∞) ≤ (a-b).order)
    (d : Bool →₀ ℕ) (hd : d.degree < n) : coeff d a = coeff d b := by
  have hlt : (d.degree : ℕ∞) < n := by exact_mod_cast hd
  have he := coeff_of_lt_order (hlt.trans_le h)
  rwa [map_sub,sub_eq_zero] at he

/-- Set the coefficient of degree k from the (k+1)st iterate.
All later iterates agree there, so this gives a fixed point. -/
private lemma fixed_series (G : R → R) (h0 : ∀ a, cc a = 0 → cc (G a) = 0)
    (h : ∀ a b, cc a = 0 → cc b = 0 → ∃ g : R, cc g = 0 ∧ G a - G b = (a-b)*g) :
    ∃ a : R, cc a = 0 ∧ G a = a := by
  let u : ℕ → R := fun n => G^[n] 0
  have hs (n : ℕ) : u (n+1) = G (u n) := Function.iterate_succ_apply' G n 0
  have hu (n : ℕ) : cc (u n) = 0 := by
    induction n with
    | zero => exact map_zero cc
    | succ n ih => rw [hs]; exact h0 _ ih
  have close (n m : ℕ) (hn : n ≤ m) : (n : ℕ∞) ≤ (u n - u m).order := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨g,hg,he⟩ := h _ _ (hu n) (hu m)
        rw [hs,hs,he]
        exact order_step hg (ih _ (Nat.le_of_succ_le_succ hn))
  let a : R := fun d => coeff d (u (d.degree + 1))
  have ha (n : ℕ) : (n : ℕ∞) ≤ (u n - a).order := by
    apply MvPowerSeries.le_order
    intro d hd
    have hdeg : d.degree < n := by exact_mod_cast hd
    rw [map_sub,sub_eq_zero]
    exact (stable_coeff (close _ _ hdeg) d (Nat.lt_succ_self _)).symm
  have ha0 : cc a = 0 := by
    change coeff 0 (u (Finsupp.degree (0 : Bool →₀ ℕ) + 1)) = 0
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hu _
  refine ⟨a,ha0,?_⟩
  apply MvPowerSeries.ext
  intro d
  obtain ⟨g,hg,he⟩ := h _ _ (hu d.degree) ha0
  have hstep : ((d.degree + 1 : ℕ) : ℕ∞) ≤ (u (d.degree+1) - G a).order := by
    rw [hs,he]
    exact order_step hg (ha _)
  exact (stable_coeff hstep d (Nat.lt_succ_self _)).symm

theorem solve_series (F : R → R) (c : ℚ) (hc : c ≠ 0) (h0 : cc (F 0) = 0)
    (h : ∀ a b : R, cc a = 0 → cc b = 0 →
      ∃ w : R, cc w = c ∧ F a - F b = (a - b) * w) :
    ∃! a : R, cc a = 0 ∧ F a = 0 := by
  let k : R := C (c⁻¹ : ℚ)
  have hk : cc k = c⁻¹ := constantCoeff_C _
  let G : R → R := fun a => a - k * F a
  have hg0 : ∀ a, cc a = 0 → cc (G a) = 0 := by
    intro a ha
    obtain ⟨w,_,he⟩ := h a 0 ha (map_zero _)
    have he' := congrArg cc he
    rw [map_sub,h0,sub_zero,map_mul,map_sub,ha,map_zero,sub_zero,zero_mul] at he'
    unfold G
    rw [map_sub,ha,map_mul,he',mul_zero,sub_zero]
  have hg : ∀ a b, cc a = 0 → cc b = 0 →
      ∃ g : R, cc g = 0 ∧ G a - G b = (a-b)*g := by
    intro a b ha hb
    obtain ⟨w,hw,he⟩ := h a b ha hb
    refine ⟨1-k*w,?_,?_⟩
    · rw [map_sub,map_one,map_mul,hk,hw,inv_mul_cancel₀ hc,sub_self]
    · calc
        _ = (a-b) - k*(F a-F b) := by unfold G; ring
        _ = _ := by rw [he]; ring
  obtain ⟨a,ha,hfix⟩ := fixed_series G hg0 hg
  have hfa : F a = 0 := by
    have hkn : k ≠ 0 := by
      intro e
      rw [e,map_zero] at hk
      exact (inv_ne_zero hc) hk.symm
    exact (mul_eq_zero.mp (sub_eq_self.mp hfix)).resolve_left hkn
  refine ⟨a,⟨ha,hfa⟩,?_⟩
  rintro b ⟨hb,hfb⟩
  obtain ⟨w,hw,he⟩ := h b a hb ha
  have hwn : w ≠ 0 := fun e => hc (by rw [← hw,e,map_zero])
  rw [hfb,hfa,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hwn)

end BarNatan
end
