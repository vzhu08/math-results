module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Iannucci

/-- All residues lie in a single interval shorter than half the modulus.
Consequently their successive differences coincide as integers. -/
theorem progress {p q M d a K r m s : ℤ} {J : ℕ}
    (hp : 2*d < p) (hr : 0 < r) (hr' : r < d)
    (ha : a = K*p + M + r) (hq : q = m*p + s)
    (hr1 : 0 < r-s) (hr1' : r-s < d)
    (hs : ∀ i : ℕ, i ≤ J → ∃ u v : ℤ, a = i*q + u*p + M + v ∧ 0 < v ∧ v < d) :
    0 < r-J*s ∧ r-J*s < d := by
  suffices h : ∀ i : ℕ, i ≤ J → 0 < r-i*s ∧ r-i*s < d from h J le_rfl
  intro i hi
  induction i with
  | zero => simpa using And.intro hr hr'
  | succ i ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    obtain ⟨u, v, he, hv, hv'⟩ := hs (i+1) hi
    have h₁ : r - ((i+1 : ℕ) : ℤ)*s - v = (u + ((i : ℤ)+1)*m - K)*p := by
      push_cast at he ⊢
      rw [hq] at he
      linear_combination he - ha
    have h₂ : u + ((i : ℤ)+1)*m - K = 0 := by
      by_contra hn
      push_cast at h₁
      rcases lt_or_gt_of_ne hn with hn | hn
      · have hm := mul_le_mul_of_nonneg_right
          (show u + ((i : ℤ)+1)*m - K ≤ -1 by omega) (show 0 ≤ p by omega)
        linarith
      · have hm := mul_le_mul_of_nonneg_right
          (show 1 ≤ u + ((i : ℤ)+1)*m - K by omega) (show 0 ≤ p by omega)
        linarith
    rw [h₂, zero_mul] at h₁
    omega

/-- The residue progression has step of magnitude at least J+2.
Compare Y. Yu, Zenodo 24721868, equations (1)–(6). -/
theorem step_large {d p j m b z s : ℤ}
    (hd : 0 < d) (hp : 2*d < p) (hj : 1 ≤ j) (hm : 1 ≤ m)
    (hb : 0 ≤ b) (hb' : b < m)
    (he : p = (m+1)*d + m*j + b + z)
    (hr : 0 < z*p-d*s) (hr' : z*p-d*s < d)
    (ht : 0 < z*p-d*s-j*s) (ht' : z*p-d*s-j*s < d) :
    j+2 ≤ s ∨ j+2 ≤ -s := by
  have hmj : j ≤ m*j := by nlinarith
  rcases lt_or_ge 0 s with hs | hs
  · left
    have hz : 1 ≤ z := by
      by_contra! h
      have hz' : z ≤ 0 := by omega
      nlinarith
    have h₀ : (m+1)*z ≤ s := by
      by_contra! h
      have h₁ := mul_le_mul_of_nonneg_right
        (show s+1 ≤ (m+1)*z by omega) hd.le
      have h₂ := mul_le_mul_of_nonneg_left
        (show (m+1)*d ≤ p by omega) (show 0 ≤ z by omega)
      linarith
    have h₁ : j < b+z := by
      by_contra! h
      have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ d+j by omega)
      have h₃ := mul_le_mul_of_nonneg_left (show p ≤ (m+1)*(d+j) by nlinarith)
        (show 0 ≤ z by omega)
      linarith
    have : m+z ≤ (m+1)*z := by nlinarith
    omega
  · right
    have hz : z < 0 := by
      by_contra! h
      rcases eq_or_lt_of_le hs with hs | hs
      · rw [hs] at hr hr'
        by_cases h' : z = 0
        · simp [h'] at hr
        · have : 1 ≤ z := by omega
          nlinarith
      · have : s ≤ -1 := by omega
        nlinarith
    let v := -z
    have hv : 1 ≤ v := by dsimp [v]; omega
    have hvp : v*p < d*(-s) := by dsimp [v]; linarith
    have hvs : 2*v < -s := by
      have h := mul_lt_mul_of_pos_left hp (show 0 < v by omega)
      exact lt_of_mul_lt_mul_left (by linarith : d*(2*v) < d*(-s)) hd.le
    rcases le_or_gt (-s) ((m+1)*v) with h | h
    · have h₁ : p < (m+1)*d := by
        have h₂ := mul_le_mul_of_nonneg_left h hd.le
        exact lt_of_mul_lt_mul_left (by linarith : v*p < v*((m+1)*d)) (by omega)
      dsimp [v] at hvs
      omega
    · have h₁ : j < b := by
        by_contra! hn
        have h₂ := mul_le_mul_of_nonneg_right
          (show (m+1)*v+1 ≤ -s by omega) (show 0 ≤ d+j by omega)
        have h₃ := mul_le_mul_of_nonneg_left (show p ≤ (m+1)*(d+j) by nlinarith)
          (show 0 ≤ v by omega)
        dsimp [v] at h₂ h₃
        linarith
      have : m+1 ≤ (m+1)*v := by nlinarith
      omega

end Iannucci
