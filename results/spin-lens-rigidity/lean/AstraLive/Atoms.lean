import AstraLive.SpinBase

namespace SpectralGeometry.Spin

variable {q n x y z w : ℤ}

private lemma same_div {a b : ℤ} (h : q ∣ a-b) : q ∣ a ↔ q ∣ b := by
  obtain ⟨k,hk⟩ := h
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨m-k, by linear_combination hm - hk⟩
  · rintro ⟨m,hm⟩
    exact ⟨m+k, by linear_combination hm + hk⟩

private lemma opp_div {a b : ℤ} (h : q ∣ a+b) : q ∣ a ↔ q ∣ b := by
  obtain ⟨k,hk⟩ := h
  constructor <;> rintro ⟨m,hm⟩ <;> exact ⟨k-m, by linear_combination hk - hm⟩

private lemma half_shift (h : 2 ∣ q) : shift q x y ↔ q ∣ y-x-q/2 := by
  have hh := Int.mul_ediv_cancel' h
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have he : 2*(y-x-q/2) = 2*(q*m) := by linear_combination hm - hh
    omega
  · rintro ⟨m,hm⟩
    exact ⟨m, by linear_combination 2 * hm + hh⟩

private lemma cancel_entry (heven : 4 ∣ n → 2 ∣ q)
    (hc : q ∣ x+y ∨ (4 ∣ n ∧ shift q x y)) (t : ℤ) :
    entry q n x t + entry q n y t = 0 := by
  rcases hc with ho|⟨hn,hs⟩
  · have hp (u : ℤ) : parity q y u = -parity q x u := by
      have h₁ : q ∣ y-u ↔ q ∣ x+u := opp_div (by rw [show y-u+(x+u) = x+y by ring]; exact ho)
      have h₂ : q ∣ y+u ↔ q ∣ x-u := opp_div (by rw [show y+u+(x-u) = x+y by ring]; exact ho)
      simp only [parity, h₁, h₂]
      ring
    simp only [entry, hp]
    split <;> ring
  · have hh := Int.mul_ediv_cancel' (heven hn)
    obtain ⟨m,hm⟩ := (half_shift (heven hn)).mp hs
    have h₁ : q ∣ y-t ↔ q ∣ x-(t+q/2) :=
      same_div ⟨m+1, by linear_combination hm + hh⟩
    have h₂ : q ∣ y+t ↔ q ∣ x+(t+q/2) :=
      same_div ⟨m, by linear_combination hm⟩
    have h₃ : q ∣ y-(t+q/2) ↔ q ∣ x-t :=
      same_div ⟨m, by linear_combination hm⟩
    have h₄ : q ∣ y+(t+q/2) ↔ q ∣ x+t :=
      same_div ⟨m+1, by linear_combination hm + hh⟩
    simp only [entry, parity, hn, ↓reduceIte, h₁, h₂, h₃, h₄]
    ring

private lemma positive_self (hq : 0 < q) (heven : 4 ∣ n → 2 ∣ q) (hx : ¬ q ∣ 2*x) :
    0 < entry q n x x := by
  have h₁ : ¬ q ∣ x+x := by rw [← two_mul]; exact hx
  have hp : parity q x x = 1 := by simp [parity,h₁]
  rw [entry, hp]
  split
  · rename_i hn
    have hh := Int.mul_ediv_cancel' (heven hn)
    have h₂ : ¬ q ∣ x-(x+q/2) := by
      rintro ⟨m,hm⟩
      have hdiv : q ∣ q/2 := ⟨-m, by linear_combination -hm⟩
      have := Int.le_of_dvd (by omega : 0 < q/2) hdiv
      omega
    simp only [parity, h₂, ↓reduceIte]
    split <;> omega
  · omega

private lemma positive_match (heven : 4 ∣ n → 2 ∣ q) (hp : 0 < entry q n y x) :
    q ∣ x-y ∨ (4 ∣ n ∧ shift q (-x) y) := by
  by_cases h : q ∣ y-x
  · left
    obtain ⟨m,hm⟩ := h
    exact ⟨-m, by linear_combination -hm⟩
  right
  by_cases hn : 4 ∣ n
  · refine ⟨hn,(half_shift (heven hn)).mpr ?_⟩
    by_cases h' : q ∣ y+(x+q/2)
    · obtain ⟨m,hm⟩ := h'
      have hh := Int.mul_ediv_cancel' (heven hn)
      exact ⟨m-1, by linear_combination hm - hh⟩
    simp only [entry, parity, h, hn, h', ↓reduceIte] at hp
    split_ifs at hp <;> omega
  simp only [entry, parity, h, hn, ↓reduceIte] at hp
  split at hp <;> omega

private lemma negative_match (heven : 4 ∣ n → 2 ∣ q) (hp : entry q n y x < 0) :
    q ∣ x+y ∨ (4 ∣ n ∧ shift q x y) := by
  by_cases h : q ∣ y+x
  · left
    rw [add_comm]
    exact h
  right
  by_cases hn : 4 ∣ n
  · refine ⟨hn,(half_shift (heven hn)).mpr ?_⟩
    by_cases h' : q ∣ y-(x+q/2)
    · rw [← sub_sub] at h'
      exact h'
    simp only [entry, parity, h, hn, h', ↓reduceIte] at hp
    split_ifs at hp <;> omega
  simp only [entry, parity, h, hn, ↓reduceIte] at hp
  split at hp <;> omega

theorem atoms {q n x y z w : ℤ} (hq : 0 < q) (heven : 4 ∣ n → 2 ∣ q)
    (hz : ¬ q ∣ 2*z)
    (he : ∀ t : ℤ, entry q n x t + entry q n y t = entry q n z t + entry q n w t) :
    (((q ∣ x-z ∨ (4 ∣ n ∧ shift q (-x) z)) ∨ (q ∣ x-w ∨ (4 ∣ n ∧ shift q (-x) w))) ∨
      ((q ∣ x+y ∨ (4 ∣ n ∧ shift q x y)) ∧ (q ∣ z+w ∨ (4 ∣ n ∧ shift q z w)))) ∨
      (q ∣ 2*x ∨ (4 ∣ n ∧ shift q x x)) := by
  by_cases hx : q ∣ 2*x
  · exact Or.inr (Or.inl hx)
  left
  by_cases hp : 0 < entry q n z x
  · exact Or.inl (Or.inl (positive_match heven hp))
  by_cases hp' : 0 < entry q n w x
  · exact Or.inl (Or.inr (positive_match heven hp'))
  right
  have hxy : entry q n y x < 0 := by
    have := positive_self hq heven hx
    have := he x
    omega
  have hc := negative_match heven hxy
  refine ⟨hc, negative_match heven ?_⟩
  have heq := he z
  rw [cancel_entry heven hc] at heq
  have := positive_self hq heven hz
  omega

end SpectralGeometry.Spin
