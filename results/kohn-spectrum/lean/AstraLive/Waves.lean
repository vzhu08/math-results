import AstraLive.Modes

namespace Kohn

private lemma swap_modes {K : ℕ} {f m} (h : Modes K f m) :
    Modes K (fun a b => f b a) (fun q x y => m q y⁻¹ x⁻¹) := by
  induction h with
  | atom A B C D ha hb he =>
    convert Modes.atom B A C D hb ha he.symm using 1
    · funext a b
      ring
    · funext q x y
      simp only [inv_inv, and_comm]
  | add _ _ ih ij => exact ih.add ij
  | scale c _ ih => exact ih.scale c
  | zero => exact Modes.zero

private lemma inv_order (w : ℂ) : orderOf w⁻¹ = orderOf w := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [inv_pow, pow_orderOf_eq_one, inv_one]
  · have h := pow_orderOf_eq_one w⁻¹
    rw [inv_pow, inv_eq_one] at h
    exact orderOf_dvd_of_pow_eq_one h

private lemma single_modes {K : ℕ} {w v : ℂ} (hw : w^K = 1) (hv : v^K = 1)
    (ho : orderOf w = orderOf v) : Modes K (single w v) (edge · w v) := by
  have hiw : (w⁻¹)^K = 1 := by rw [inv_pow, hw, inv_one]
  by_cases he : w = v
  · subst v
    convert Modes.atom w w⁻¹ 0 w⁻¹ hw hiw (inv_order w).symm using 1
    · funext a b
      simp [single]
    · funext q x y
      simp [edge, wt]
  · have hiv : (v⁻¹)^K = 1 := by rw [inv_pow, hv, inv_one]
    have f := Modes.atom w v⁻¹ (w-v)⁻¹ 0 hw hiv (ho.trans (inv_order v).symm)
    have g := Modes.atom v w⁻¹ (v-w)⁻¹ 0 hv hiw (ho.symm.trans (inv_order w).symm)
    convert f.add g using 1
    · funext a b
      have hneg : (v-w)⁻¹ = -(w-v)⁻¹ := by rw [← neg_sub, inv_neg]
      simp only [single, he, ↓reduceIte, hneg, div_eq_mul_inv]
      ring
    · funext q x y
      simp [edge, wt, he, Ne.symm he]

private lemma range_modes {K : ℕ} (f : ℕ → ℕ → ℕ → ℂ) (m : ℕ → Bool → ℂ → ℂ → ℂ)
    (h : ∀ i, Modes K (f i) (m i)) (k : ℕ) :
    Modes K (fun a b => ∑ i ∈ Finset.range k, f i a b)
      (fun q x y => ∑ i ∈ Finset.range k, m i q x y) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Modes.zero
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h k)

theorem wave_modes {k t K : ℕ} (hk : 0 < k) (hd : k ∣ K) (ht : k.Coprime t)
    {z : ℂ} (hz : IsPrimitiveRoot z k) :
    Modes K (fun a b => wave k t z a b + wave k t z b a) (mass k t z) := by
  have term (i : ℕ) : Modes K (single (z^i) ((z^i)^t)) (edge · (z^i) ((z^i)^t)) := by
    let w := z^i
    have hw : w^k = 1 := by rw [show w = z^i from rfl, pow_right_comm, hz.pow_eq_one, one_pow]
    have ho := orderOf_dvd_of_pow_eq_one hw
    have hwK : w^K = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.trans hd)
    refine single_modes hwK (by rw [pow_right_comm, hwK, one_pow]) ?_
    apply Nat.dvd_antisymm
    · apply (ht.of_dvd_left ho).dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
    · apply orderOf_dvd_of_pow_eq_one
      rw [pow_right_comm, pow_orderOf_eq_one, one_pow]
  have hs := range_modes (K := K)
    (fun i a b => single (z^i) ((z^i)^t) a b + single (z^i) ((z^i)^t) b a)
    (fun i q x y => edge q (z^i) ((z^i)^t) x y + edge q (z^i) ((z^i)^t) y⁻¹ x⁻¹)
    (fun i => (term i).add (swap_modes (term i))) k
  convert hs.scale (k : ℂ)⁻¹ using 1
  · funext a b
    have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [wave, wave, ← add_div, Finset.sum_add_distrib, div_eq_iff hk₀, mul_comm (k : ℂ)⁻¹,
      mul_assoc, inv_mul_cancel₀ hk₀, mul_one]
  · funext q x y
    rw [mass, div_eq_mul_inv, mul_comm]

end Kohn
