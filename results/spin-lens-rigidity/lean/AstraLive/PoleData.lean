import AstraLive.Fibers

noncomputable section
namespace SpectralGeometry.Spin
namespace ResidueAux

variable {q p r u v k s : ℤ}

/-- The regular term and the repeated-pole correction together recover the
reciprocal sine, with Lean's convention that the inverse of zero is zero. -/
private lemma trig (a b : ℝ) :
    Real.sin (b-a)^3 * (Real.sin a)⁻¹ =
      2*Real.sin (b-a)^2 *
        (Real.cos a / (Real.cos (b-a) - Real.cos (b+a)) -
          Real.cos (b-a) * (Real.cos b / (Real.cos (b-a) - Real.cos (b+a)))) +
      (Real.cos (b-a) * (if Real.cos (b+a) = Real.cos (b-a) then Real.cos a else 0) -
        (if Real.cos (b+a) = Real.cos (b-a) then Real.cos b else 0)) := by
  have hden : Real.cos (b-a) - Real.cos (b+a) = 2*Real.sin a*Real.sin b := by
    rw [Real.cos_sub,Real.cos_add]
    ring
  by_cases h : Real.cos (b+a) = Real.cos (b-a)
  · have hnum : Real.cos (b-a) * Real.cos a - Real.cos b = Real.sin (b-a)*Real.sin a := by
      rw [Real.cos_sub,Real.sin_sub]
      linear_combination Real.cos b * Real.sin_sq_add_cos_sq a
    rw [ite_eq_left h, ite_eq_left h, hnum, h, sub_self, div_zero, div_zero,
      mul_zero, sub_self, mul_zero, zero_add]
    by_cases ha : Real.sin a = 0
    · simp [ha]
    have hb : Real.sin b = 0 := by
      rw [h, sub_self] at hden
      exact (mul_eq_zero.mp hden.symm).resolve_left (mul_ne_zero (by norm_num) ha)
    have hs : Real.sin (b-a)^2 = Real.sin a^2 := by
      rw [Real.sin_sub,hb,zero_mul,zero_sub,neg_sq,mul_pow]
      have hc : Real.cos b ^ 2 = 1 := by simpa [hb] using Real.sin_sq_add_cos_sq b
      rw [hc,one_mul]
    rw [show Real.sin (b-a)^3 = Real.sin (b-a)*Real.sin (b-a)^2 by ring, hs]
    field_simp
  · have hnum : Real.cos a - Real.cos (b-a) * Real.cos b = Real.sin (b-a)*Real.sin b := by
      rw [Real.cos_sub,Real.sin_sub]
      linear_combination -Real.cos a * Real.sin_sq_add_cos_sq b
    have hn := sub_ne_zero.mpr (Ne.symm h)
    rw [hden] at hn
    obtain ⟨h₁,hb⟩ := mul_ne_zero_iff.mp hn
    have ha := (mul_ne_zero_iff.mp h₁).2
    rw [ite_eq_right h, ite_eq_right h, mul_zero, sub_zero, add_zero,
      ← mul_div_assoc, ← sub_div, hnum, hden]
    field_simp

private lemma rep_mod (hq : 0 < q) (hr : Odd r) (hi : 2*q ∣ p*r-1)
    (h : pole q (p*k) = pole q k) : 2*q ∣ p*k-r*k := by
  obtain ⟨m,hm⟩ := hi
  obtain ⟨t,ht⟩ := hr
  rcases (pole_eq hq).mp h with ⟨n,hn⟩|⟨n,hn⟩
  · refine ⟨(t+1)*n-m*k,?_⟩
    linear_combination (r+1) * hn - k * hm + q*n * ht
  · refine ⟨m*k-t*n,?_⟩
    linear_combination k * hm - (r-1) * hn - q*n * ht

private def repeated (q p e k : ℤ) :=
  if pole q (p*k) = pole q k then weight q p e k else 0

private lemma repeated_inverse (hq : 0 < q) (hp : Odd p) (hr : Odd r)
    (hi : 2*q ∣ p*r-1) (e k : ℤ) : repeated q r e k = repeated q p e k := by
  have same (i j : ℤ) (h : 2*q ∣ i-j) : pole q i = pole q j :=
    (pole_eq hq).mpr (Or.inl (dvd_trans (dvd_mul_left q 2) h))
  unfold repeated
  by_cases h : pole q (p*k) = pole q k
  · have hc := rep_mod hq hr hi h
    have h' := (same _ _ hc).symm.trans h
    rw [ite_eq_left h,ite_eq_left h']
    obtain ⟨m,hm⟩ := hc
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hh : (p-e)*k = (r-e)*k + 2*q*m := by linear_combination hm
    have hadd : angle q ((p-e)*k) = angle q ((r-e)*k) + m*(2*Real.pi) := by
      rw [hh]
      unfold angle
      push_cast
      field_simp
    rw [weight,weight,hadd,Real.cos_add_int_mul_two_pi]
  · have h' : pole q (r*k) ≠ pole q k := by
      intro hr'
      have hi' : 2*q ∣ r*p-1 := by rw [mul_comm r p]; exact hi
      exact h ((same _ _ (rep_mod hq hp hi' hr')).symm.trans hr')
    rw [ite_eq_right h,ite_eq_right h']

private def simple (q p e k : ℤ) :=
  weight q p e k / (pole q k - pole q (p*k))

private lemma identity (hp : Odd p) (hs : s = 1 ∨ s = -1) (q k : ℤ) :
    (sn q s k)^3 * (sn q ((p-s)/2) k)⁻¹ =
      2*(sn q s k)^2 * (simple q p s k - pole q k * simple q p (-s) k) +
      (pole q k * repeated q p s k - repeated q p (-s) k) := by
  have he : 2*((p-s)/2) = p-s := by
    obtain ⟨t,ht⟩ := hp
    omega
  let a := angle q ((p-s)*k)
  let b := angle q ((p-(-s))*k)
  have hba : b-a = angle q (2*s*k) := by
    unfold b a angle
    push_cast
    ring
  have hab : b+a = angle q (2*(p*k)) := by
    unfold b a angle
    push_cast
    ring
  have hcos : Real.cos (b-a) = pole q k := by
    rw [hba,pole]
    rcases hs with rfl|rfl
    · rw [mul_one]
    · rw [show angle q (2*(-1)*k) = -angle q (2*k) by unfold angle; push_cast; ring,
        Real.cos_neg]
  have ht := trig a b
  rw [hcos,hba,hab] at ht
  rw [sn,sn,he]
  exact ht

private lemma zero_channel (hs : s = 1 ∨ s = -1) (hz : sn q s k = 0) (x : ℤ) :
    sn q x k = 0 := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hz
  refine Real.sin_eq_zero_iff.mpr ⟨x*s*m,?_⟩
  rw [Int.cast_mul, mul_assoc, hm]
  unfold angle
  rcases hs with rfl|rfl <;> push_cast <;> ring

end ResidueAux

open ResidueAux in
theorem residue_data {q p r u v s : ℤ} (hq : 0 < q) (hp : Odd p) (hr : Odd r)
    (hu : Odd u) (hv : Odd v) (hi : 2*q ∣ p*r-1) (hj : 2*q ∣ u*v-1)
    (hs : s = 1 ∨ s = -1)
    (hd : ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ k : ℤ,
      (if pole q (p*k) = pole q k then weight q p e k else 0) =
      (if pole q (u*k) = pole q k then weight q u e k else 0))
    (hf : ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ k : ℤ,
      weight q p e k / (pole q k - pole q (p*k)) + weight q r e k / (pole q k - pole q (r*k)) =
      weight q u e k / (pole q k - pole q (u*k)) + weight q v e k / (pole q k - pole q (v*k)))
    (k : ℤ) :
    (sn q ((p-s)/2) k)⁻¹ + (sn q ((r-s)/2) k)⁻¹ =
      (sn q ((u-s)/2) k)⁻¹ + (sn q ((v-s)/2) k)⁻¹ := by
  by_cases hz : sn q s k = 0
  · simp only [zero_channel hs hz]
  have hs' : -s = 1 ∨ -s = -1 := by omega
  have hd' (e : ℤ) (he : e = 1 ∨ e = -1) : repeated q p e k = repeated q u e k :=
    hd e he k
  have hf' (e : ℤ) (he : e = 1 ∨ e = -1) :
      simple q p e k + simple q r e k = simple q u e k + simple q v e k :=
    hf e he k
  apply mul_left_cancel₀ (pow_ne_zero 3 hz)
  rw [mul_add, mul_add, identity hp hs, identity hr hs, identity hu hs, identity hv hs]
  rw [repeated_inverse hq hp hr hi, repeated_inverse hq hp hr hi,
    repeated_inverse hq hu hv hj, repeated_inverse hq hu hv hj, hd' s hs, hd' (-s) hs']
  linear_combination 2*(sn q s k)^2 * hf' s hs -
    2*(sn q s k)^2*pole q k * hf' (-s) hs'

end SpectralGeometry.Spin
