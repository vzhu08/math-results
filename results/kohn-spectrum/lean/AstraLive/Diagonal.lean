import Mathlib.Analysis.Complex.Basic

namespace Kohn

def Pattern (f : ℕ → ℕ → ℂ) (c : ℕ) : Prop :=
  ∀ p q : ℕ, f (p + c) q = if c ∣ p ∧ c ∣ q ∧ (2*c) ∣ (p+q)
    then (-1 : ℂ) ^ (q/c) * f (p+q+c) 0 else 0

private lemma descend {f : ℕ → ℕ → ℂ} {c : ℕ} (hc : 0 < c)
    (hs : ∀ p q : ℕ, f (p+c) q = f (q+c) p)
    (hz : ∀ a b : ℕ, 0 < a → a < c → f a b = 0)
    (ha : ∀ a b : ℕ, f a b = - f b a) (p q : ℕ) :
    f (p+c) q = if c ∣ q then (-1 : ℂ) ^ (q/c) * f (p+q+c) 0 else 0 := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    by_cases hq : q < c
    · rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp
      · rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt hpos hq), ha, hz q _ hpos hq, neg_zero]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hq)
    rw [ha, hs u (p+c), ih u (by omega) (p+c)]
    simp only [Nat.dvd_add_self_right, Nat.add_div_right _ hc, show p+c+u = p+(u+c) by omega]
    split <;> simp [pow_succ]

theorem pattern {f : ℕ → ℕ → ℂ} {c : ℕ} (hc : 0 < c)
    (hs : ∀ p q : ℕ, f (p+c) q = f (q+c) p)
    (hz : ∀ a b : ℕ, 0 < a → a < c → f a b = 0)
    (ha : ∀ a b : ℕ, f a b = - f b a) : Pattern f c := by
  have hd := descend hc hs hz ha
  have ho (m : ℕ) (hm : c ∣ m) (hn : ¬ (2*c) ∣ m) : f (m+c) 0 = 0 := by
    have hodd : Odd (m/c) := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨t, ht⟩
      refine hn ⟨t, ?_⟩
      calc
        m = m / c * c := (Nat.div_mul_cancel hm).symm
        _ = 2 * c * t := by rw [ht]; ring
    have he := hd 0 m
    rw [hs 0 m, ite_eq_left hm, hodd.neg_one_pow, zero_add, neg_one_mul] at he
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp he)
  intro p q
  by_cases hp : c ∣ p
  · by_cases hq : c ∣ q
    · by_cases hsum : 2*c ∣ p+q
      · simpa [hp, hq, hsum] using hd p q
      · simp [hd p q, hsum, ho (p+q) (dvd_add hp hq) hsum]
    · simp [hd p q, hq]
  · rw [hs p q, hd q p]
    simp [hp]

private lemma opposite_sign {c p q : ℕ} (hc : 0 < c) (hp : c ∣ p) (hq : c ∣ q)
    (ht : 2*c ∣ p+(q+c)) :
    (-1 : ℂ)^((q+c)/c) = -(-1 : ℂ)^((p+c)/c) := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨v, rfl⟩ := hq
  obtain ⟨t, ht⟩ := ht
  have h : u + v + 1 = 2 * t := by
    apply Nat.eq_of_mul_eq_mul_left hc
    calc
      c * (u + v + 1) = c*u + (c*v+c) := by ring
      _ = 2*c*t := ht
      _ = c*(2*t) := by ring
  rw [Nat.add_div_right _ hc, Nat.add_div_right _ hc,
    Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc, pow_succ, pow_succ]
  rcases Nat.even_or_odd u with hu | hu
  · have hv : Odd v := by rw [Nat.even_iff] at hu; rw [Nat.odd_iff]; omega
    simp [hu.neg_one_pow, hv.neg_one_pow]
  · have hv : Even v := by rw [Nat.odd_iff] at hu; rw [Nat.even_iff]; omega
    simp [hu.neg_one_pow, hv.neg_one_pow]

theorem skew_pos {f : ℕ → ℕ → ℂ} {c : ℕ} (hc : 0 < c)
    (hz : ∀ a b : ℕ, 0 < a → a < c → f a b = 0)
    (h : Pattern f c) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : f a b = - f b a := by
  have small (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hlt : x < c) : f y x = 0 := by
    by_cases hyl : y < c
    · exact hz y x hy hyl
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hyl)
    simp [h p x, Nat.not_dvd_of_pos_of_lt hx hlt]
  by_cases hlt : a < c
  · rw [hz a b ha hlt, small a b ha hb hlt, neg_zero]
  by_cases hlt' : b < c
  · rw [hz b a hb hlt', small b a hb ha hlt', neg_zero]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hlt)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hlt')
  rw [h p (q+c), h q (p+c), show q+(p+c) = p+(q+c) by omega]
  simp only [Nat.dvd_add_self_right]
  by_cases hg : c ∣ p ∧ c ∣ q ∧ 2*c ∣ p+(q+c)
  · rw [ite_eq_left hg, ite_eq_left ⟨hg.2.1, hg.1, hg.2.2⟩,
      opposite_sign hc hg.1 hg.2.1 hg.2.2, neg_mul]
  · have hg' : ¬ (c ∣ q ∧ c ∣ p ∧ 2*c ∣ p+(q+c)) := fun h' => hg ⟨h'.2.1, h'.1, h'.2.2⟩
    rw [ite_eq_right hg, ite_eq_right hg', neg_zero]

end Kohn
