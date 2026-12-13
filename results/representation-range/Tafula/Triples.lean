module

public import Tafula.Envelope
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Tafula
open Finset
open scoped Classical

/-- Ordered pair count on the nonnegative integers, including repetitions. -/
def pairs (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ x ∈ range (n+1), if x ∈ A ∧ n-x ∈ A then 1 else 0

/-- Ordered triple count, by first summand. -/
def triples (A : Set ℕ) (n : ℕ) : ℕ :=
  ∑ a ∈ range (n+1), if a ∈ A then pairs A (n-a) else 0

theorem translate (A : Set ℕ) {a : ℕ} (ha : a ∈ A) (m : ℕ) :
    pairs A m ≤ triples A (a+m) := by
  unfold triples
  have h := single_le_sum (f := fun b => if b ∈ A then pairs A (a+m-b) else 0)
    (s := range (a+m+1)) (fun _ _ => Nat.zero_le _) (a := a) (mem_range.mpr (by omega))
  simpa only [ite_eq_left ha, Nat.add_sub_cancel_left] using h

theorem large_member (A : Set ℕ) {n : ℕ} (hp : triples A n ≠ 0) :
    ∃ a ∈ A, a ≤ n ∧ n ≤ 3*a := by
  unfold triples at hp
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero hp
  have ha' : a ∈ A := by by_contra he; simp [he] at h
  rw [ite_eq_left ha'] at h
  unfold pairs at h
  obtain ⟨b,hb,k⟩ := exists_ne_zero_of_sum_ne_zero h
  have hb' : b ∈ A ∧ n-a-b ∈ A := by by_contra he; simp [he] at k
  rw [mem_range] at ha hb
  by_cases h1 : n ≤ 3*a
  · exact ⟨a,ha',by omega,h1⟩
  by_cases h2 : n ≤ 3*b
  · exact ⟨b,hb'.1,by omega,h2⟩
  exact ⟨_,hb'.2,by omega,by omega⟩

theorem obstruction (A : Set ℕ) {a m : ℕ} (ha : a ∈ A)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n : ℕ, a ≤ n → n ≤ a+m → (triples A n : ℝ) ≤ B) :
    (triples A m : ℝ) ≤ ((m : ℝ) + 1) * B := by
  unfold triples at ⊢
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ range (m+1), B := by
      apply sum_le_sum
      intro x _
      by_cases he : x ∈ A
      · rw [ite_eq_left he]
        exact le_trans (Nat.cast_le.mpr (translate A ha (m-x)))
          (h (a+(m-x)) (by omega) (by omega))
      · simpa [he] using hB
    _ = _ := by simp

/-- Two-sided bounds, after multiplying by n. -/
def Fits (A : Set ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * g n ^ 3 ≤ (n : ℝ) * triples A n ∧
    (n : ℝ) * triples A n ≤ C * g n ^ 3

theorem no_triples (A : Set ℕ) : ¬ Fits A f := by
  rintro ⟨c,C,hc,hC,n₀,h⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (max (3 * (n₀:ℝ)) (384*C/c))
  have bound := hi.trans (Nat.cast_lt (α := ℝ) |>.mpr (q_large i))
  have hn : 3*n₀ < q i := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) bound)
  have hq : 384*C < (q i:ℝ)*c := (div_lt_iff₀ hc).mp
    (lt_of_le_of_lt (le_max_right _ _) bound)
  have hq1 := q_one i
  have hqp : 0 < (q i:ℝ) := by linarith
  have hm : q i ≤ q i^2 := Nat.le_self_pow (by decide) _
  have hN : q i ≤ q i^8 := Nat.le_self_pow (by decide) _
  have hmN : q i ^ 2 ≤ q i ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have htr : triples A (q i^8) ≠ 0 := by
    have lb := (h (q i^8) (by omega)).1
    have hfp := f_pos (one_le_pow₀ hq1 (n := 8))
    push_cast at lb
    intro h0
    rw [h0, Nat.cast_zero, mul_zero] at lb
    exact (not_lt_of_ge lb) (by positivity)
  obtain ⟨a,ha,haN,hNa⟩ := large_member A htr
  have hub (n : ℕ) (han : a ≤ n) (hnm : n ≤ a + q i^2) :
      (triples A n : ℝ) ≤ 192*C*(q i:ℝ) := by
    have hx : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hlo : (q i:ℝ)^8 ≤ 3*n := by
      exact_mod_cast (show q i ^ 8 ≤ 3*n by omega)
    have hhi : (n:ℝ) ≤ 2*(q i:ℝ)^8 := by
      exact_mod_cast (show n ≤ 2*q i ^ 8 by omega)
    apply le_of_mul_le_mul_left _ (show 0 < (q i:ℝ)^8 by positivity)
    calc
      _ ≤ (3*(n:ℝ)) * (triples A n:ℝ) := by gcongr
      _ = 3 * ((n:ℝ) * triples A n) := by ring
      _ ≤ 3 * (C * f n ^ 3) := mul_le_mul_of_nonneg_left (h n (by omega)).2 (by norm_num)
      _ ≤ 3 * (C * (4*(q i:ℝ)^3)^3) := by
        have := f_pos hx
        gcongr
        exact f_valley i hx hhi
      _ = _ := by ring
  have last := obstruction A ha (by positivity) hub
  have low := (h (q i^2) (by omega)).1
  push_cast at last low
  rw [f_peak] at low
  have sq1 := one_le_pow₀ hq1 (n := 2)
  have contra : c * ((q i:ℝ)^2)^3 < c * ((q i:ℝ)^2)^3 := by
    calc
      _ ≤ _ := low
      _ ≤ (q i:ℝ)^2 * (((q i:ℝ)^2 + 1) * (192*C*(q i:ℝ))) := by gcongr
      _ ≤ (q i:ℝ)^2 * (((q i:ℝ)^2 + (q i:ℝ)^2) * (192*C*(q i:ℝ))) := by gcongr
      _ = 384*C*(q i:ℝ)^5 := by ring
      _ < ((q i:ℝ)*c)*(q i:ℝ)^5 := by gcongr
      _ = _ := by ring
  exact lt_irrefl _ contra

end Tafula
