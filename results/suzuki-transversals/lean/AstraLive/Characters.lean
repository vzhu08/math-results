import AstraLive.Suzuki

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

def tr (m : ℕ) (x : F) : F := ∑ i ∈ range (2*m+1), x^(2^i)

def ch (m : ℕ) (k x : F) : ℝ := if tr m (k*x) = 0 then 1 else -1

omit [Fintype F] [DecidableEq F] in
private theorem tr_add (m : ℕ) (x y : F) :
    tr m (x+y) = tr m x + tr m y := by
  simp only [tr, add_pow_char_pow, sum_add_distrib]

omit [Fintype F] [DecidableEq F] in
private theorem tr_one (m : ℕ) : tr m (1 : F) = 1 := by
  simp [tr, show (2 : F) = 0 by simpa using CharP.cast_eq_zero F 2]

omit [DecidableEq F] in
private theorem tr_cases (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (x : F) :
    tr m x = 0 ∨ tr m x = 1 := by
  have hx : x^(2^(2*m+1)) = x := hq ▸ FiniteField.pow_card x
  have ht : tr m x ^ 2 = tr m x := by
    calc
      _ = ∑ i ∈ range (2*m+1), x^(2^(i+1)) := by
        change frobenius F 2 (∑ i ∈ range (2*m+1), x^(2^i)) = _
        rw [map_sum]
        exact sum_congr rfl fun i _ => by rw [frobenius_def, ← pow_mul, pow_succ]
      _ = _ := by
        unfold tr
        rw [sum_range_succ, sum_range_succ' (fun i => x^(2^i)), hx]
        simp
  have : tr m x * (tr m x - 1) = 0 := by rw [mul_sub, ← sq, ht, mul_one, sub_self]
  exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp

omit [Fintype F] [CharP F 2] in
theorem ch_zero (m : ℕ) (k : F) : ch m k 0 = 1 := by
  simp [ch, tr]

omit [Fintype F] [CharP F 2] in
theorem ch_trivial (m : ℕ) (x : F) : ch m 0 x = 1 := by
  simp [ch, tr]

theorem ch_add (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (k x y : F) :
    ch m k (x+y) = ch m k x * ch m k y := by
  unfold ch
  rw [mul_add, tr_add]
  rcases tr_cases m hq (k*x) with h|h <;> rcases tr_cases m hq (k*y) with u|u <;>
    simp [h,u,CharTwo.add_self_eq_zero]

theorem ch_sum (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (k : F) (hk : k ≠ 0) :
    ∑ x, ch m k x = 0 := by
  have hz : ch m k k⁻¹ = -1 := by simp [ch, mul_inv_cancel₀ hk, tr_one]
  have hu := Equiv.sum_comp (Equiv.addRight k⁻¹) (ch m k)
  change (∑ x, ch m k (x+k⁻¹)) = ∑ x, ch m k x at hu
  simp only [ch_add m hq, hz, ← sum_mul] at hu
  linarith

theorem dual_orthog (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (x y : F) :
    (∑ k, ch m k x * ch m k y) = if x = y then (Fintype.card F : ℝ) else 0 := by
  simp only [← ch_add m hq]
  by_cases h : x = y
  · subst y
    simp [CharTwo.add_self_eq_zero, ch_zero]
  have hne : x+y ≠ 0 := fun h0 => h (add_right_cancel (h0.trans (CharTwo.add_self_eq_zero y).symm))
  rw [ite_eq_right h, ← ch_sum m hq (x+y) hne]
  exact sum_congr rfl fun k _ => by simp only [ch, mul_comm k]

omit [DecidableEq F] [CharP F 2] in
theorem power_perm (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) :
    Function.Bijective (fun x : F => x^(2^(m+1)+1)) := by
  let θ := 2^(m+1)
  have hθ : 1 ≤ θ := Nat.one_le_pow _ _ (by decide)
  have inv (x : F) : (x^(θ+1))^(θ-1) = x := by
    have he : (θ+1)*(θ-1)+1 = Fintype.card F * 2 := by
      have ht : θ*θ = Fintype.card F * 2 := by
        unfold θ
        rw [← pow_add, hq, ← pow_succ, show m+1+(m+1) = 2*m+1+1 by omega]
      have hmul : θ ≤ θ*θ := Nat.le_mul_of_pos_right θ hθ
      rw [← ht, Nat.mul_sub_left_distrib, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    by_cases hx : x = 0
    · have hh : 1 < θ := by unfold θ; rw [pow_succ]; have := Nat.two_pow_pos m; omega
      simp [hx, show θ-1 ≠ 0 by omega]
    apply mul_right_cancel₀ hx
    rw [← pow_mul, ← pow_succ, he, pow_mul, FiniteField.pow_card, sq]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h =>
    (inv x).symm.trans ((congrArg (fun z : F => z^(θ-1)) h).trans (inv y)), rfl⟩

theorem ch_nontrivial (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m+1)) (k : F) (hk : k ≠ 0) :
    (∑ t : F, ch m k (t^(2^(m+1)+1))) = 0 ∧
    ∃ r : F, ch m k (r^(2^(m+1)+1)) = -1 := by
  have hp := power_perm m hq
  obtain ⟨r,hr⟩ := hp.surjective k⁻¹
  exact ⟨(Equiv.sum_comp (Equiv.ofBijective _ hp) _).trans (ch_sum m hq k hk), r, by
    change r^(2^(m+1)+1) = k⁻¹ at hr
    rw [hr]; simp [ch, mul_inv_cancel₀ hk, tr_one]⟩

end SuzukiTransversal
