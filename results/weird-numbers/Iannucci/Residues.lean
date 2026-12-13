module

public import Iannucci.Step

@[expose] public section
namespace Iannucci

/-- An intermediate estimate implicit in Yu's quadratic excess bound.
Here the bound is expressed directly in terms of p − M. -/
theorem quotient_sq {p q M d a : ℤ} {J : ℕ}
    (hd : 2 ≤ d) (hp : p = M+d) (hl : d < M) (hpq : p < q)
    (he : a + p*q = M*(1+p+q)) (hJ₀ : J*q ≤ a) (hJ : a < (J+1)*q)
    (hs : ∀ i : ℕ, i ≤ J → ∃ u v : ℤ, a = i*q + u*p + M + v ∧ 0 < v ∧ v < d) :
    ((J : ℤ)+1)^2 < d := by
  by_cases hj : J = 0
  · subst J
    norm_num
    omega
  have hj' : 1 ≤ (J : ℤ) := by omega
  obtain ⟨K,r,ha,hr,hr'⟩ := hs 0 (by omega)
  obtain ⟨u,v,h₁,hv,hv'⟩ := hs 1 (by omega)
  simp only [Nat.cast_zero, zero_mul, zero_add] at ha
  simp only [Nat.cast_one, one_mul] at h₁
  let m := K-u
  let s := r-v
  let b := K-m*J
  let z := M-m*d-K
  have hq : q = m*p+s := by dsimp [m,s]; nlinarith
  have hv₁ : 0 < r-s := by dsimp [s]; omega
  have hv₂ : r-s < d := by dsimp [s]; omega
  have hm : 1 ≤ m := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg (show m ≤ 0 by omega) (show 0 ≤ p by omega)
    omega
  obtain ⟨ht,ht'⟩ := progress (by omega : 2*d < p) hr hr' ha hq hv₁ hv₂ hs
  have hR : a = J*q+b*p+M+(r-J*s) := by
    dsimp [b]
    rw [ha, hq]
    ring
  have hb' : b < m := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ p by omega)
    linarith
  have hb : 0 ≤ b := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_right (show b ≤ -1 by omega) (show 0 ≤ p by omega)
    linarith
  have hz : p = (m+1)*d+m*J+b+z := by
    dsimp [b, z]
    linear_combination hp
  have hz' : z*p-d*s = r := by
    dsimp [z]
    rw [show d = p-M by omega]
    rw [hq] at he
    linear_combination ha - he
  have h := step_large (by omega : 0 < d) (by omega : 2*d < p) hj' hm hb hb' hz
    (by rw [hz']; exact hr) (by rw [hz']; exact hr')
    (by rw [hz']; exact ht) (by rw [hz']; exact ht')
  rcases h with h | h
  · have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (J : ℤ) by omega)
    nlinarith
  · have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (J : ℤ) by omega)
    nlinarith

end Iannucci
