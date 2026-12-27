import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

theorem xi_ge {m r : ℕ} (h : r ≤ m) : r^(m-r) ≤ xi m :=
  Finset.le_sup (f := fun i : ℕ => i^(m-i)) (mem_range.mpr (Nat.lt_succ_of_le h))

private theorem xi_max (m : ℕ) : ∃ r ≤ m, r^(m-r) = xi m := by
  obtain ⟨r,hr,he⟩ := (range (m+1)).exists_mem_eq_sup
    ⟨m,mem_range.mpr (by omega)⟩ (fun i => i^(m-i))
  exact ⟨r,Nat.le_of_lt_succ (mem_range.mp hr),he.symm⟩

private theorem three_wins (m : ℕ) (h : 6 ≤ m) : 2^(m-2) < 3^(m-3) := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [show n+1-2 = (n-2)+1 by omega, show n+1-3 = (n-3)+1 by omega,
      pow_succ, pow_succ]
    omega

theorem optimizing (m : ℕ) (h : 6 ≤ m) : ∃ r, 3 ≤ r ∧ r < m ∧ r^(m-r) = xi m := by
  obtain ⟨r,hr,he⟩ := xi_max m
  have hb := (three_wins m h).trans_le (xi_ge (show 3 ≤ m by omega))
  have ht : 1 ≤ 2^(m-2) := Nat.pow_pos (by decide)
  refine ⟨r, ?_, ?_, he⟩
  · by_contra! hl
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [Nat.sub_zero, zero_pow (by omega : m ≠ 0)] at he
      omega
    · rw [one_pow] at he
      omega
    · omega
  · by_contra! hg
    rw [Nat.sub_eq_zero_of_le hg, pow_zero] at he
    omega

private theorem triple (m : ℕ) (hm : 6 ≤ m) : 3*xi m ≤ xi (m+1) := by
  obtain ⟨r,hr,h,he⟩ := optimizing m hm
  have hs := xi_ge (show r ≤ m+1 by omega)
  rw [show m+1-r = (m-r)+1 by omega, pow_succ, he, mul_comm] at hs
  exact (Nat.mul_le_mul_right _ hr).trans hs

theorem beats_star (n : ℕ) (hn : 7 ≤ n) : 2^(n-1) < xi n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ m h ih =>
    have ht := triple m (by omega)
    rw [show m+1-1 = (m-1)+1 by omega, pow_succ]
    omega

theorem arithmetic (n : ℕ) (hn : 3 ≤ n) : Arithmetic n := by
  refine ⟨fun k r h => xi_ge h, ?_, ?_, ?_, ?_⟩
  · by_cases h : n ≤ 6
    · rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl <;>
        decide +kernel
    have hu := triple (n-1) (by omega)
    rw [show n-1+1 = n by omega] at hu
    have hb := beats_star n (by omega)
    rw [show n-1 = (n-2)+1 by omega, pow_succ] at hb
    rw [bound, ite_eq_right h]
    omega
  · by_cases h : n ≤ 6
    · rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl <;>
        decide +kernel
    simp only [bound, ite_eq_right h, le_refl]
  · intro h
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl <;>
      decide +kernel
  · intro r hr he h
    have hb := beats_star n h
    have hs := Nat.lt_two_pow_self (n := n-1)
    by_contra! hh
    rcases (show n-r = 0 ∨ n-r = 1 by omega) with e | e
    · rw [e, pow_zero] at he
      omega
    · rw [e, pow_one] at he
      omega

private theorem small_times_large (k l : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 6) (hl : 7 ≤ l) :
    bound k * bound l < bound (k+l-1) := by
  have hstep (a : ℕ) (ha : 7 ≤ a) : 2 * bound a < bound (a+1) := by
    have ht := triple a (by omega)
    have hb := beats_star a ha
    have hp : 1 ≤ 2^(a-1) := Nat.pow_pos (by decide)
    simp only [bound, show ¬a ≤ 6 by omega, show ¬a+1 ≤ 6 by omega, ite_false]
    omega
  have step (i : ℕ) (hi : 1 ≤ i) : 2^i * bound l < bound (i+l) := by
    induction i, hi using Nat.le_induction with
    | base => rw [pow_one, Nat.add_comm]; exact hstep _ hl
    | succ i _ ih =>
      rw [pow_succ', mul_assoc, show i+1+l = i+l+1 by omega]
      exact (Nat.mul_le_mul_left _ ih.le).trans_lt (hstep _ (by omega))
  rw [show bound k = 2^(k-1) by simp [bound,hk'], show k+l-1 = (k-1)+l by omega]
  exact step _ (by omega)

theorem product_bound : ProductBound := by
  intro k l hk hl
  by_cases h : k ≤ 6 ∧ l ≤ 6
  · have he : bound k * bound l = 2^(k+l-1-1) := by
      rw [show bound k = 2^(k-1) by simp [bound,h.1], show bound l = 2^(l-1) by simp [bound,h.2],
        ← pow_add, show k-1+(l-1) = k+l-1-1 by omega]
    rw [he]
    by_cases hn : k+l-1 ≤ 6
    · simp [bound,hn,show ¬7 ≤ k+l-1 by omega]
    rw [bound, ite_eq_right hn]
    have ht := beats_star (k+l-1) (by omega)
    omega
  suffices hs : bound k * bound l < bound (k+l-1) from ⟨hs.le,fun _ => hs⟩
  by_cases hk' : k ≤ 6
  · exact small_times_large k l hk hk' (by omega)
  by_cases hl' : l ≤ 6
  · rw [mul_comm, add_comm k]
    exact small_times_large l k hl hl' (by omega)
  obtain ⟨r,hr,hkr,he⟩ := optimizing k (by omega)
  obtain ⟨s,hs,hls,hf⟩ := optimizing l (by omega)
  have hx := xi_ge (show r+s-1 ≤ k+l-1 by omega)
  rw [show k+l-1-(r+s-1) = k-r+(l-s) by omega, pow_add] at hx
  have hu := Nat.pow_lt_pow_left (show r < r+s-1 by omega) (by omega : k-r ≠ 0)
  have hv := Nat.pow_lt_pow_left (show s < r+s-1 by omega) (by omega : l-s ≠ 0)
  rw [he] at hu
  rw [hf] at hv
  simp only [bound,hk',hl',show ¬k+l-1 ≤ 6 by omega,ite_false]
  have hw := (Nat.mul_le_mul (show 1+xi k ≤ (r+s-1)^(k-r) by omega)
    (show 1+xi l ≤ (r+s-1)^(l-s) by omega)).trans hx
  omega

end CommutingTransformations
