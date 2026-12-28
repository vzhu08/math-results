import AstraLive.Channel
import AstraLive.Shift
import AstraLive.Exceptional

namespace SpectralGeometry.Spin
variable {q x y z w : ℤ}

lemma pair_flip (hx : inversePair q x y) : inversePair q (-(x+1)) (-(y+1)) := by
  unfold inversePair at *
  rw [show -(x+1) + -(y+1) + 2 * -(x+1) * -(y+1) = x+y+2*x*y by ring]
  exact hx

lemma flip_dvd {a b : ℤ} : q ∣ -(a+1) - -(b+1) ↔ q ∣ a-b := by
  rw [show -(a+1) - -(b+1) = -(a-b) by ring]
  constructor <;> rintro ⟨k,hk⟩
  · exact ⟨-k,by rw [mul_neg,← hk,neg_neg]⟩
  exact ⟨-k,by rw [mul_neg,hk]⟩

lemma undo_cancel (h : canceled q (-(x+1)) (-(y+1))) :
    q ∣ x+y+2 ∨ shift q x y := by
  rcases h with ⟨k,hk⟩ | h
  · exact .inl ⟨-k,by linear_combination -hk⟩
  right
  apply shift_swap
  unfold shift at *
  rwa [show 2*(x-y)-q = 2*(-(y+1) - -(x+1))-q by ring]

lemma sq_dvd (hx : inversePair q x y) (h : q ∣ x+y) : q ∣ 2*x^2 := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := h
  exact ⟨(2*x+1)*j-i,by linear_combination (2*x+1)*hj-hi⟩

lemma by_shift (hn : ¬ q ∣ 2*x)
    (h : canceled q x y) (h' : canceled q (-(x+1)) (-(y+1))) : shift q x y := by
  rcases h with h|h
  · rcases undo_cancel h' with h'|h'
    · have hd : q ∣ 2 := by simpa using Int.dvd_sub h' h
      exact (hn (dvd_mul_of_dvd_left hd x)).elim
    exact h'
  exact h

lemma exc_obstruction (hq : 0 < q) (hx : inversePair q x y)
    (he : exceptional q x) (hc : canceled q (-(x+1)) (-(y+1))) : q ∣ 2*(x+1) := by
  rcases hc with hs|hs
  · have hd := sq_dvd (pair_flip hx) hs
    rw [neg_sq] at hd
    exact exceptional_other hq he hd
  have h' : shift q x y := by
    apply shift_swap
    unfold shift at *
    rwa [show 2*(x-y)-q = 2*(-(y+1) - -(x+1))-q by ring]
  have hh := (shift_orders hq hx h').1
  rcases he with he|he <;> rw [he] at hh <;> omega


lemma labels (hq : 0 < q) (hx : inversePair q x y) (hz : inversePair q z w)
    (h₀ : channel q x y z w) (h₁ : channel q (x+1) (y+1) (z+1) (w+1)) :
    q ∣ x-z ∨ q ∣ y-z := by
  by_contra hn
  have hnx : ¬ q ∣ 2*x := fun h => hn (.inl (small_channel hq h₀.1 h))
  have hnz : ¬ q ∣ 2*z := by
    intro h
    obtain ⟨k,hk⟩ := small_channel hq h₀.1.symm h
    exact hn (.inl ⟨-k,by linear_combination -hk⟩)
  have hnx' : ¬ q ∣ 2*(x+1) := by
    intro h
    apply hn
    left
    simpa using small_channel hq h₁.1 h
  have hn' : ¬ (q ∣ -(x+1) - -(z+1) ∨ q ∣ -(y+1) - -(z+1)) := by
    simpa only [flip_dvd] using hn
  have hc := fun h => channel_cancel hq hx hz h₀ h hn
  have hc' := fun h => channel_cancel hq (pair_flip hx) (pair_flip hz) (channel_neg h₁) h hn'
  have he : ¬ exceptional q x := by
    intro h
    have hne := mt exc_neg.mp (not_both_exceptional hq hx h)
    exact hnx' (exc_obstruction hq hx h (hc' hne).1)
  obtain ⟨hxc,hzc⟩ := hc he
  have he' : ¬ exceptional q (-(x+1)) := by
    intro h
    have hxc' : canceled q (-(-(x+1)+1)) (-(-(y+1)+1)) := by simpa using hxc
    have hd := exc_obstruction hq (pair_flip hx) h hxc'
    rw [show 2*(-(x+1)+1) = -(2*x) by ring] at hd
    obtain ⟨k,hk⟩ := hd
    exact hnx ⟨-k,by linear_combination -hk⟩
  obtain ⟨hxc',hzc'⟩ := hc' he'
  exact hn (shifted hq hx hz (by_shift hnx hxc hxc') (by_shift hnz hzc hzc') h₀.1 h₁.1)

end SpectralGeometry.Spin

open SpectralGeometry.Spin

theorem SpectralGeometry.spinLabelRigidity
    (q x y z w : ℤ) (hq : 0 < q) (hx : inversePair q x y) (hz : inversePair q z w)
    (h₀ : channel q x y z w) (h₁ : channel q (x+1) (y+1) (z+1) (w+1)) :
    2*q ∣ (2*x+1) - (2*z+1) ∨ 2*q ∣ (2*x+1) * (2*z+1) - 1 := by
  rcases labels hq hx hz h₀ h₁ with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact .inl ⟨k,by linear_combination 2*hk⟩
  obtain ⟨j,hj⟩ := hx
  exact .inr ⟨j-(2*x+1)*k,by linear_combination 2*hj - 2*(2*x+1)*hk⟩
