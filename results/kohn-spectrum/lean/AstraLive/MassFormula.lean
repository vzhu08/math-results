import AstraLive.Mass

namespace Kohn

private theorem sum_edges {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (t : ℕ) (q : Bool) {x y : ℂ} (hx : x^k = 1) (hy : y^k = 1) :
    (∑ i ∈ Finset.range k, edge q (z^i) ((z^i)^t) x y) =
      ((if x^t = y then (1 : ℂ) else 0) + (if y^t = x ∧ x ≠ y then (1 : ℂ) else 0)) *
        wt q x y := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, hi, hix⟩ := hz.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, hjy⟩ := hz.eq_pow_of_pow_eq_one hy
  simp only [edge, Finset.sum_add_distrib, add_mul]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [hix]
      by_cases h : x^t = y <;> simp [h]
    · intro a ha hai
      have hax : z^a ≠ x := fun he => hai (hz.pow_inj (Finset.mem_range.mp ha) hi
        (he.trans hix.symm))
      simp [hax]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [hjy]
      by_cases h : y^t = x <;> simp [h, ne_comm, ite_mul]
    · intro a ha haj
      have hay : z^a ≠ y := fun he => haj (hz.pow_inj (Finset.mem_range.mp ha) hj
        (he.trans hjy.symm))
      simp [hay]

theorem mass_formula {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (t : ℕ) (q : Bool) {x y : ℂ} (hx : x^k = 1) (hy : y^k = 1) :
    mass k t z q x y =
      ((if x^t = y then (1 : ℂ) else 0) + (if y^t = x ∧ x ≠ y then (1 : ℂ) else 0)) *
        (wt q x y + wt q y⁻¹ x⁻¹) / (k : ℂ) := by
  have hx' : x⁻¹ ^ k = 1 := by rw [inv_pow, hx, inv_one]
  have hy' : y⁻¹ ^ k = 1 := by rw [inv_pow, hy, inv_one]
  rw [mass, Finset.sum_add_distrib, sum_edges hk hz t q hx hy, sum_edges hk hz t q hy' hx',
    mul_add]
  by_cases h : x = y
  · subst y
    simp only [inv_pow, ne_eq, inv_inj]
  · simp only [inv_pow, inv_inj, ne_eq, h, Ne.symm h, not_false_eq_true, and_true]
    rw [add_comm (if y ^ t = x then (1 : ℂ) else 0) (if x ^ t = y then (1 : ℂ) else 0)]

end Kohn
