import AstraLive.Normalize
import AstraLive.TrigResidue

namespace SpectralGeometry.Spin

private lemma signed_sn (q x k : ℤ) : sn q (-x) k = -sn q x k := by
  simp [sn, angle, neg_div]

theorem sine_channel {q x y z w : ℤ} (hq : 0 < q)
    (hd : divisor q x = divisor q y) (hz : divisor q x = divisor q z)
    (hw : divisor q x = divisor q w)
    (h : ∀ k : ℤ, (sn q x k)⁻¹ + (sn q y k)⁻¹ = (sn q z k)⁻¹ + (sn q w k)⁻¹)
    (recover : ∀ {n a b c d : ℤ}, 1 < n → n ≠ 15 → IsCoprime a n → IsCoprime b n →
      IsCoprime c n → IsCoprime d n → b ≡ a [ZMOD 2] → c ≡ a [ZMOD 2] → d ≡ a [ZMOD 2] →
      (∀ k : ℤ, cs n (a*k) + cs n (b*k) + cs n (c*k) + cs n (d*k) = 0) →
      cs n a = -cs n b ∨ cs n a = -cs n c ∨ cs n a = -cs n d) : channel q x y z w := by
  refine ⟨hz, ?_⟩
  intro he t
  by_cases hx : q ∣ 2*x
  · have vanish (a : ℤ) (ha : divisor q x = divisor q a) :
        entry q (reduced q x) a t = 0 := by
      have hxa := small_channel hq ha hx
      have haa : q ∣ a+a := by
        rw [show a+a = 2*x - 2*(x-a) by ring]
        exact Int.dvd_sub hx (Int.dvd_mul_of_dvd_right hxa)
      have := Normalization.cancel_entry (even_channel hq (x := x)) (Or.inl haa) t
      omega
    rw [vanish x rfl, vanish y hd, vanish z hz, vanish w hw]
  obtain ⟨n,v,hn,h15,norm⟩ := normalize_pair hq hx he
  have hz' : divisor q (-z) = divisor q x := by simp only [divisor, Int.gcd_neg]; exact hz.symm
  have hw' : divisor q (-w) = divisor q x := by simp only [divisor, Int.gcd_neg]; exact hw.symm
  obtain ⟨ax,_,sx⟩ := norm x rfl
  obtain ⟨ay,py,sy⟩ := norm y hd.symm
  obtain ⟨az,pz,sz⟩ := norm (-z) hz'
  obtain ⟨aw,pw,sw⟩ := norm (-w) hw'
  have hs (k : ℤ) :
      cs n (v x*k) + cs n (v y*k) + cs n (v (-z)*k) + cs n (v (-w)*k) = 0 := by
    simp only [cs, ← sx k, ← sy k, ← sz k, ← sw k, signed_sn, inv_neg]
    linear_combination h k
  have pair {a b : ℤ} (ha : divisor q a = divisor q x) (hb : divisor q b = divisor q x)
      (hab : cs n (v a) = -cs n (v b)) :
      entry q (reduced q x) a t + entry q (reduced q x) b t = 0 := by
    have hab' : sn q a 1 = -sn q b 1 := by
      rw [(norm a ha).2.2, (norm b hb).2.2, mul_one, mul_one]
      rwa [cs, cs, ← inv_neg, inv_inj] at hab
    have hh := cancel_sine hq (ha.trans hb.symm) hab' t
    rwa [reduced, ha] at hh
  have neg (a : ℤ) : entry q (reduced q x) (-a) t + entry q (reduced q x) a t = 0 :=
    Normalization.cancel_entry (even_channel hq) (Or.inl (by simp)) t
  have negz := neg z
  have negw := neg w
  have h1 := hs 1
  simp only [mul_one] at h1
  rcases recover hn h15 ax ay az aw py pz pw hs with hxy | hxz | hxw
  · have h₁ := pair rfl hd.symm hxy
    have h₂ := pair hz' hw' (by linear_combination h1 - hxy)
    omega
  · have h₁ := pair rfl hz' hxz
    have h₂ := pair hd.symm hw' (by linear_combination h1 - hxz)
    omega
  · have h₁ := pair rfl hw' hxw
    have h₂ := pair hd.symm hz' (by linear_combination h1 - hxw)
    omega

end SpectralGeometry.Spin
