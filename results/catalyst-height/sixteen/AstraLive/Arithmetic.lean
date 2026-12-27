import AstraLive.Site

namespace CatalystHeight

private lemma ends_positive {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 2 ≤ x*y*z) : 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z := by
  have hx' : x ≠ 0 := fun e => by rw [e,zero_mul,zero_mul] at h; omega
  have hy' : y ≠ 0 := fun e => by rw [e,mul_zero,zero_mul] at h; omega
  have hz' : z ≠ 0 := fun e => by rw [e,mul_zero] at h; omega
  omega

/-- Two tied sites would increase the switched product by at least four. -/
private lemma one_strict (a b c : Site) (hp : 2 ≤ a.r*b.r*c.r)
    (hs : 8*(a.s*b.s*c.r - a.r*b.r*c.r) ≤ 30) :
    a.q < a.p ∨ b.q < b.p := by
  rcases lt_or_eq_of_le a.ord with ha | ha
  · exact .inl ha
  rcases lt_or_eq_of_le b.ord with hb | hb
  · exact .inr hb
  have hmul := mul_le_mul (a.tie ha).2 (b.tie hb).2
    (add_nonneg b.hr zero_le_one) a.hs
  have hinc : (a.r+b.r+1)*c.r ≤ a.s*b.s*c.r - a.r*b.r*c.r := by
    linarith only [mul_le_mul_of_nonneg_right hmul c.hr]
  obtain ⟨hx,hy,hz⟩ := ends_positive a.hr b.hr c.hr hp
  have hx' := mul_le_mul_of_nonneg_left hz (show 0 ≤ a.r+b.r+1 by omega)
  have hz' := mul_le_mul_of_nonneg_right (show 3 ≤ a.r+b.r+1 by omega) c.hr
  have ha' : a.r = 1 := by linarith only [hx,hy,hx',hs,hinc]
  have hb' : b.r = 1 := by linarith only [hx,hy,hx',hs,hinc]
  rw [ha',hb',one_mul,one_mul] at hp
  linarith only [hp,hz',hinc,hs]

/-- Use the strict estimate at two sites, reserving the factor three for
the remaining site, whether tied or not. -/
private lemma factor_bound (a : Site) {t : ℤ} (h : 8*t ≤ 15*(a.p+a.q)) :
    t ≤ 3*a.p^2 ∧ (a.q < a.p → 32*t ≤ 45*a.p^2) := by
  have ho := a.ord
  by_cases e : a.p = 1
  · rw [e] at h ho ⊢
    rw [one_pow]
    omega
  have h2 : 2 ≤ a.p := by have := a.hp; omega
  have hq : a.q < a.p := lt_of_le_of_ne ho (fun h => e (a.tie h).1)
  have hq' : a.q ≤ a.p-1 := by omega
  have hv := mul_nonneg (show 0 ≤ 3*a.p-2 by omega) (show 0 ≤ a.p-2 by omega)
  have ht : 32*t ≤ 45*a.p^2 := by linarith only [hq',h,hv]
  exact ⟨by linarith only [ht,sq_nonneg a.p],fun _ => ht⟩

private lemma strict_pair_false (a b c : Site) (ea : a.q < a.p) (eb : b.q < b.p)
    (hbase : 27*(a.p*b.p*c.p) - 15 ≤ 8*(a.r*b.r*c.r))
    (ha : 8*(b.r*c.r) ≤ 15*(a.p+a.q))
    (hb : 8*(a.r*c.r) ≤ 15*(b.p+b.q))
    (hc : 8*(a.r*b.r) ≤ 15*(c.p+c.q)) : False := by
  have hu := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a.hp b.hp) c.hp
  have hp : 2 ≤ a.r*b.r*c.r := by omega
  by_cases hbig : 2 ≤ a.p*b.p*c.p
  · have hx := (factor_bound a ha).2 ea
    have hy := (factor_bound b hb).2 eb
    have hz := (factor_bound c hc).1
    have hxy := mul_le_mul hx hy
      (mul_nonneg (by decide : (0:ℤ) ≤ 32) (mul_nonneg a.hr c.hr)) (by positivity)
    have hxyz := mul_le_mul hxy hz (mul_nonneg a.hr b.hr) (by positivity)
    have ht : 1024*(a.r*b.r*c.r)^2 ≤ 6075*(a.p*b.p*c.p)^2 := by
      linarith only [hxyz]
    have hlo : 39*(a.p*b.p*c.p) ≤ 16*(a.r*b.r*c.r) := by
      linarith only [hbase,hbig]
    have hs := mul_self_le_mul_self (show 0 ≤ 39*(a.p*b.p*c.p) by omega) hlo
    have hs' := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) hbig
    linarith only [ht,hs,hs']
  · have ha' := a.hp
    have hb' := b.hp
    have ha0 : 0 ≤ a.p := by omega
    have hb0 : 0 ≤ b.p := by omega
    have ht := mul_le_mul_of_nonneg_left c.hp (mul_nonneg ha0 hb0)
    have ht' := mul_le_mul_of_nonneg_left hb' ha0
    have ht'' := mul_le_mul_of_nonneg_right ha' hb0
    have hap : a.p = 1 := by omega
    have hbp : b.p = 1 := by omega
    have hx : b.r*c.r ≤ 1 := by omega
    have hy : a.r*c.r ≤ 1 := by omega
    have hxy := mul_le_mul hx hy (mul_nonneg a.hr c.hr) zero_le_one
    have hz := (ends_positive a.hr b.hr c.hr hp).2.2
    have hh := mul_le_mul hp hz zero_le_one (mul_nonneg (mul_nonneg a.hr b.hr) c.hr)
    linarith only [hxy,hh]

theorem arithmetic_false (a b c : Site)
    (hbase : 27*(a.p*b.p*c.p) - 15 ≤ 8*(a.r*b.r*c.r))
    (hab : 8*(a.s*b.s*c.r) ≤ 27*(a.p*b.p*c.p) + 15)
    (hac : 8*(a.s*b.r*c.s) ≤ 27*(a.p*b.p*c.p) + 15)
    (hbc : 8*(a.r*b.s*c.s) ≤ 27*(a.p*b.p*c.p) + 15)
    (ha : 8*(b.r*c.r) ≤ 15*(a.p+a.q))
    (hb : 8*(a.r*c.r) ≤ 15*(b.p+b.q))
    (hc : 8*(a.r*b.r) ≤ 15*(c.p+c.q)) : False := by
  have hu := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a.hp b.hp) c.hp
  have hp : 2 ≤ a.r*b.r*c.r := by omega
  have h01 := one_strict a b c hp (by linarith only [hbase,hab])
  have h02 := one_strict a c b (by linarith only [hp]) (by linarith only [hbase,hac])
  have h12 := one_strict b c a (by linarith only [hp]) (by linarith only [hbase,hbc])
  rcases h01 with x | y
  · rcases h12 with y | z
    · exact strict_pair_false a b c x y hbase ha hb hc
    · exact strict_pair_false a c b x z (by linarith only [hbase]) (by linarith only [ha]) hc hb
  · rcases h02 with x | z
    · exact strict_pair_false a b c x y hbase ha hb hc
    · exact strict_pair_false b c a y z (by linarith only [hbase])
        (by linarith only [hb]) (by linarith only [hc]) ha

end CatalystHeight
