import AstraLive.TrigResidue

namespace SpectralGeometry.Spin
open Real

variable {n a b c d k u v : ℤ}

def same (n a b : ℤ) := a ≡ b [ZMOD n] ∨ a ≡ -b [ZMOD n]

lemma same.symm (h : same n a b) : same n b a := by
  rcases h with h|h
  · exact .inl h.symm
  exact .inr (by simpa using h.symm.neg)

lemma same.trans (h : same n a b) (h' : same n b c) : same n a c := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact .inl (h.trans h')
  · exact .inr (h.trans h')
  · exact .inr (h.trans h'.neg)
  exact .inl (by simpa using h.trans h'.neg)

lemma same.cancel (hk : IsCoprime k n) (h : same n (a*k) (b*k)) : same n a b := by
  have cancel {x y : ℤ} (h : x*k ≡ y*k [ZMOD n]) : x ≡ y [ZMOD n] := by
    rw [Int.modEq_iff_dvd, ← sub_mul] at h
    exact Int.modEq_iff_dvd.mpr (hk.symm.dvd_of_dvd_mul_right h)
  exact h.imp cancel (fun he => cancel (by rwa [neg_mul]))

lemma cs_same (hn : 0 < n) (h : same n a b) (hc : cs n a ≠ -cs n b) (hk : Odd k) :
    cs n (a*k) = cs n (b*k) := by
  have eqv {x y : ℤ} (h : x ≡ y [ZMOD n]) :
      (cs n x = cs n y ∧ cs n (x*k) = cs n (y*k)) ∨
      (cs n x = -cs n y ∧ cs n (x*k) = -cs n (y*k)) := by
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
    rw [show y = x + n*j by omega, add_mul,mul_assoc n,
      cs_period hn,cs_period hn]
    rcases Int.even_or_odd j with hj|hj
    · exact .inl (by rw [hj.neg_one_zpow, (hj.mul_right k).neg_one_zpow, one_mul,one_mul]; simp)
    exact .inr (by rw [hj.neg_one_zpow, (hj.mul hk).neg_one_zpow]; simp)
  rcases h with h|h
  · rcases eqv h with h|h
    · exact h.2
    exact (hc h.1).elim
  rcases eqv h with h|h
  · exact (hc (by simpa [cs_neg] using h.1)).elim
  simpa [neg_mul,cs_neg] using h.2

lemma peak_max (hn : 1 < n) (ha : IsCoprime a n) :
    |cs n a| ≤ cs n 1 ∧ (|cs n a| = cs n 1 → same n a 1) := by
  obtain ⟨t,ht,ht',_,hr,he⟩ := centered hn ha
  rw [he]
  rcases ht.eq_or_lt with ht|ht
  · subst t
    exact ⟨le_rfl,fun _ => hr⟩
  have h := cs_decreasing one_pos ht ht'
  exact ⟨h.le, fun hh => (h.ne hh).elim⟩

lemma no_duplicate (hn : 1 < n) (ha : IsCoprime a n) (hc : IsCoprime c n)
    (hd : IsCoprime d n) (hab : cs n a ≠ -cs n b) (hac : cs n a ≠ -cs n c)
    (he : ∀ k : ℤ, cs n (a*k) + cs n (b*k) + cs n (c*k) + cs n (d*k) = 0) :
    ¬ same n a b := by
  intro h
  obtain ⟨k,ho,hk,hk'⟩ := peak_index ha
  have hp : 0 < n := by omega
  have hm := cs_pos one_pos (by omega : 2*1 ≤ n)
  have hm' := (cs_abs_eq hp (.inl hk')).trans (abs_of_pos hm)
  have hb := cs_same hp h hab ho
  have hc' := peak_max hn (hc.mul_left hk)
  have hd' := peak_max hn (hd.mul_left hk)
  have hcm : |cs n (c*k)| = cs n 1 := by
    have := he k
    have := hd'.1
    have := hc'.1
    rcases abs_cases (cs n (a*k)) with h|h <;> linarith [abs_le.mp hd'.1, le_abs_self (cs n (c*k)),
      neg_le_abs (cs n (c*k))]
  have hs := same.cancel hk ((show same n (a*k) 1 from .inl hk').trans (hc'.2 hcm).symm)
  have hh := cs_same hp hs hac ho
  rcases abs_cases (cs n (a*k)) with h|h <;> linarith [he k,abs_le.mp hd'.1]

end SpectralGeometry.Spin
