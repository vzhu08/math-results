module

public import Iannucci.Residues

@[expose] public section
namespace Iannucci

/-- Eliminate q from a+dq = M(M+d+1) and a < r q. The remaining
coefficient inequality only needs a separate check when M is small. -/
theorem eliminate {M d a r q : ℤ}
    (hm : 3 ≤ M) (hgap : M ≤ 7 ∨ 15 ≤ M) (hl : d < M)
    (hq : M+d+2 ≤ q) (hr : 1 ≤ r) (hsq : r^2 < d)
    (ha : a+d*q = M*(M+d+1)) (hu : a < r*q) :
    3*a < M*(M+3) := by
  have hd : 2 ≤ d := by nlinarith
  have h₀ : 2*r ≤ d := by nlinarith [sq_nonneg (r-1)]
  by_cases hsm : M ≤ 7 ∧ 5 ≤ d
  · obtain ⟨h₁,h₂⟩ := hsm
    have ht := mul_le_mul_of_nonneg_left hq (show 0 ≤ d by omega)
    nlinarith
  have hc : 3*r*(M+d+1) ≤ (d+r)*(M+3) := by
    by_cases h₁ : r = 1
    · subst r
      nlinarith
    by_cases h₂ : r ≤ 3
    · have h₃ : 5 ≤ d := by nlinarith [show 2 ≤ r by omega]
      have h₄ : 15 ≤ M := by omega
      have h₅ := mul_le_mul_of_nonneg_right h₄ (show 0 ≤ d-2*r by omega)
      rcases (show r = 2 ∨ r = 3 by omega) with h | h <;> subst r <;> nlinarith
    · have h₃ : 5*r-3 ≤ d := by nlinarith
      have h₄ := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ d-2*r by omega)
      nlinarith
  have hmain : (d+r)*a < r*(M*(M+d+1)) := by
    rw [← ha]
    nlinarith [mul_lt_mul_of_pos_left hu (show 0 < d by omega)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d+r by omega)
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ M by omega)]

theorem bound {M p q a : ℕ} (hm : 3 ≤ M) (hgap : M ≤ 7 ∨ 15 ≤ M)
    (hp : M < p) (hp' : p < 2*M) (hpq : p+2 ≤ q)
    (he : a + p*q = M*(1+p+q))
    (hs : ∀ b : ℕ, b*q ≤ a → M < (a-b*q)%p) :
    3*a < M*(M+3) := by
  let J := a/q
  have hq : 0 < q := by omega
  have hJ₀ : J*q ≤ a := Nat.div_mul_le_self a q
  have hJ : a < (J+1)*q := by
    rw [Nat.succ_mul]
    have h := Nat.div_add_mod a q
    rw [Nat.mul_comm q] at h
    have hu := Nat.mod_lt a hq
    unfold J
    omega
  have hh : (a : ℤ) + p*q = (M : ℤ)*(1+p+q) := by exact_mod_cast he
  have hh' : (a : ℤ) < ((J : ℤ)+1)*q := by exact_mod_cast hJ
  have hr : ∀ i : ℕ, i ≤ J → ∃ u v : ℤ,
      (a : ℤ) = i*(q : ℤ)+u*p+M+v ∧ 0 < v ∧ v < (p : ℤ)-M := by
    intro i hi
    have h₁ := (Nat.mul_le_mul_right q hi).trans hJ₀
    have h₂ := hs i h₁
    have h₃ := Nat.mod_lt (a-i*q) (by omega : 0 < p)
    refine ⟨((a-i*q)/p : ℕ), ((a-i*q)%p : ℕ) - (M : ℤ), ?_, by omega, by omega⟩
    have heq := Nat.div_add_mod (a-i*q) p
    rw [Nat.mul_comm p] at heq
    have h₄ : a = i*q+(a-i*q)/p*p+(a-i*q)%p := by omega
    have h₅ : (a : ℤ) = (i : ℤ)*q + (((a-i*q)/p : ℕ) : ℤ)*p + ((a-i*q)%p : ℕ) := by
      exact_mod_cast h₄
    linarith
  obtain ⟨_,v,_,hv,hv'⟩ := hr 0 (Nat.zero_le _)
  have hsq := quotient_sq (M := M) (d := (p : ℤ)-M) (by omega) (by omega) (by omega)
    (by omega) hh (by exact_mod_cast hJ₀) hh' hr
  have hJz : 0 ≤ (J : ℤ) := Int.natCast_nonneg _
  have h := eliminate (M := M) (by omega) (by omega) (by omega) (by omega)
    (by omega) hsq (by linarith) hh'
  exact_mod_cast h

end Iannucci
