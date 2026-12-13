module

public import Iannucci.Bound
public import Iannucci.Divisors

@[expose] public section
namespace Iannucci

/-- Excess of the sum of all positive divisors over twice the number. -/
def excess (n : ℕ) : ℕ := (∑ x ∈ n.divisors, x) - 2*n

/-- Slightly stronger upper bound than Iannucci (2015), equation (6). -/
theorem strong {k p q : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (ho : 2 < p) (hpq : p < q) (hw : Nat.Weird (2^k*p*q)) :
    let M := 2^(k+1)-1
    let a := excess (2^k*p*q)
    M < a ∧ 3*a < M*(M+3) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := reduction hk hp hq ho hpq hw
  have hm : 3 ≤ 2^(k+1)-1 := by
    have h : (2 : ℕ)^2 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hgap : 2^(k+1)-1 ≤ 7 ∨ 15 ≤ 2^(k+1)-1 := by
    by_cases ht : k ≤ 2
    · have h : (2 : ℕ)^(k+1) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have h : (2 : ℕ)^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
  exact ⟨h₃, bound hm hgap h₁ h₂ (by omega) h₄ h₅⟩

/-- Douglas E. Iannucci, On primitive weird numbers of the form 2^k p q,
§3, conjecture (6). The upper bound is written without division. -/
theorem conjecture_six {k p q : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (ho : 2 < p) (hpq : p < q) (hw : Nat.Weird (2^k*p*q)) :
    let M := 2^(k+1)-1
    let a := excess (2^k*p*q)
    M < a ∧ 3*a < (M+1)*(M+2) := by
  obtain ⟨hl,hu⟩ := strong hk hp hq ho hpq hw
  refine ⟨hl, hu.trans ?_⟩
  nlinarith

end Iannucci

#print axioms Iannucci.quotient_sq
#print axioms Iannucci.strong
#print axioms Iannucci.conjecture_six
