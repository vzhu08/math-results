import AstraLive.SpinBase

namespace SpectralGeometry.Spin

private lemma other_match {q x y z w : ℤ} (hx : inversePair q x y)
    (hz : inversePair q z w) (h : q ∣ x-w) : q ∣ y-z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  obtain ⟨c,hc⟩ := h
  refine ⟨(1 + 2*y) * (a - b - (1 + 2*z)*c) - 2*a*(y-z), ?_⟩
  linear_combination (1+2*y) * (ha - hb - (1+2*z)*hc) - 2*(y-z)*ha

theorem match_pair {q x y z w : ℤ} (_hq : 0 < q) (hx : inversePair q x y)
    (hz : inversePair q z w) (h₀ : q ∣ x-z ∨ q ∣ x-w ∨ q ∣ y-z ∨ q ∣ y-w) :
    q ∣ x-z ∨ q ∣ y-z := by
  rcases h₀ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (other_match hx hz h)
  · exact Or.inr h
  · have hy : inversePair q y x := by
      unfold inversePair
      rw [show y + x + 2*y*x = x + y + 2*x*y by ring]
      exact hx
    exact Or.inl (other_match hy hz h)

theorem both_reflect {q x y z w : ℤ} (_hq : 0 < q) (hx : inversePair q x y)
    (hz : inversePair q z w) (h : shift q (-x) z) (h' : shift q (-y) w) :
    (q ∣ x-z ∨ q ∣ y-z) ∨ (q ∣ x+y ∧ q ∣ z+w) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  have hs : q ∣ 2 * (x+y) := by
    refine ⟨a-b + 1+u+v + (1+2*u)*w - (1+2*v)*x, ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    linear_combination 2 * (ha - hb) + (1+2*w)*hu + (1-2*x)*hv
  obtain ⟨t,ht⟩ := hs
  rcases (show 2 ∣ t ∨ 2 ∣ t+1 by omega) with ⟨s,hs⟩ | ⟨s,hs⟩
  · right
    constructor
    · refine ⟨s, ?_⟩
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
      linear_combination ht + q*hs
    · refine ⟨1+u+v-s, ?_⟩
      apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
      linear_combination hu + hv - ht - q*hs
  · left
    right
    refine ⟨s-1-u, ?_⟩
    apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
    linear_combination ht + q*hs - hu

end SpectralGeometry.Spin
