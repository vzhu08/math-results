import AstraLive.Atoms
import AstraLive.Small
import AstraLive.Match

namespace SpectralGeometry.Spin

variable {q x y z w : ℤ}

lemma pair_swap (hx : inversePair q x y) : inversePair q y x := by
  unfold inversePair at *
  rw [show y+x+2*y*x = x+y+2*x*y by ring]
  exact hx

lemma shift_swap (h : shift q x y) : shift q y x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨-k-1,by linear_combination -hk⟩

lemma no_fixed (hq : 0 < q) (x : ℤ) : ¬ shift q x x := by
  rintro ⟨k,hk⟩
  have : (0:ℤ) = 2*k+1 := by
    apply mul_left_cancel₀ hq.ne'
    linear_combination hk
  omega

lemma no_small (hx : inversePair q x y) (hn : ¬ q ∣ 2*x) : ¬ q ∣ 2*y := by
  intro h
  apply hn
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := h
  exact ⟨2*i-(1+2*x)*j,by linear_combination 2*hi - (1+2*x)*hj⟩

def canceled (q x y : ℤ) : Prop := q ∣ x+y ∨ shift q x y

lemma cancel_swap (h : canceled q x y) : canceled q y x := by
  rcases h with h|h
  · exact Or.inl (by rwa [add_comm])
  exact Or.inr (shift_swap h)

lemma ref_swap (h : shift q (-x) y) : shift q (-y) x := by
  unfold shift at *
  simpa only [sub_neg_eq_add,add_comm] using h

private lemma inverted {a b : ℤ} (h : q ∣ a-b) : q ∣ b-a := by
  rw [← neg_sub a b]
  obtain ⟨k,hk⟩ := h
  exact ⟨-k,by rw [hk,mul_neg]⟩

private lemma channel_match {n : ℤ} (hq : 0 < q) (hev : 4 ∣ n → 2 ∣ q)
    (he : ∀ t : ℤ, entry q n x t + entry q n y t = entry q n z t + entry q n w t)
    (hnx : ¬ q ∣ 2*x) (hnz : ¬ q ∣ 2*z) (hxz : ¬ q ∣ x-z) (hxw : ¬ q ∣ x-w)
    (hnc : ¬ (canceled q x y ∧ canceled q z w)) :
    shift q (-x) z ∨ shift q (-x) w := by
  rcases atoms hq hev hnz he with (((h|h)|(h|h))|⟨h,k⟩)|(h|h)
  · exact (hxz h).elim
  · exact Or.inl h.2
  · exact (hxw h).elim
  · exact Or.inr h.2
  · exact (hnc ⟨h.imp_right And.right,k.imp_right And.right⟩).elim
  · exact (hnx h).elim
  exact (no_fixed hq x h.2).elim

theorem channel_cancel (hq : 0 < q) (hx : inversePair q x y) (hz : inversePair q z w)
    (h : channel q x y z w) (hne : ¬ exceptional q x) (hn : ¬ (q ∣ x-z ∨ q ∣ y-z)) :
    canceled q x y ∧ canceled q z w := by
  have hn₄ := mt (match_pair hq hx hz) hn
  push Not at hn₄
  obtain ⟨hxz,hxw,hyz,hyw⟩ := hn₄
  have hnx : ¬ q ∣ 2*x := fun he => hxz (small_channel hq h.1 he)
  have hnz : ¬ q ∣ 2*z := fun he => hxz (inverted (small_channel hq h.1.symm he))
  have hny := no_small hx hnx
  have hnw := no_small hz hnz
  have he := h.2 hne
  have hev := even_channel (x := x) hq
  by_contra hc
  have h₁ := channel_match hq hev he hnx hnz hxz hxw hc
  have h₂ := channel_match (y := x) (w := w) hq hev (fun t => (add_comm _ _).trans (he t))
    hny hnz hyz hyw (fun h => hc ⟨cancel_swap h.1,h.2⟩)
  have h₃ := channel_match hq hev (fun t => (he t).symm) hnz hnx
    (mt inverted hxz) (mt inverted hyz) (fun h => hc h.symm)
  have h₄ := channel_match hq hev (fun t => (add_comm _ _).trans (he t).symm) hnw hnx
    (mt inverted hxw) (mt inverted hyw) (fun h => hc ⟨h.2,cancel_swap h.1⟩)
  have hm : (shift q (-x) z ∧ shift q (-y) w) ∨ (shift q (-x) w ∧ shift q (-y) z) := by
    have h₃' := h₃.imp ref_swap ref_swap
    have h₄' := h₄.imp ref_swap ref_swap
    rcases h₁ with h|h
    · rcases h₂ with h'|h'
      · rcases h₄' with g|g
        · exact .inr ⟨g,h'⟩
        · exact .inl ⟨h,g⟩
      · exact .inl ⟨h,h'⟩
    · rcases h₂ with h'|h'
      · exact .inr ⟨h,h'⟩
      · rcases h₃' with g|g
        · exact .inl ⟨g,h'⟩
        · exact .inr ⟨h,g⟩
  rcases hm with ⟨h₅,h₆⟩ | ⟨h₅,h₆⟩
  · rcases both_reflect hq hx hz h₅ h₆ with h | ⟨h,k⟩
    · exact hn h
    exact hc ⟨Or.inl h,Or.inl k⟩
  · rcases both_reflect hq hx (pair_swap hz) h₅ h₆ with (h|h) | ⟨h,k⟩
    · exact hxw h
    · exact hyw h
    exact hc ⟨Or.inl h,cancel_swap (Or.inl k)⟩

end SpectralGeometry.Spin
