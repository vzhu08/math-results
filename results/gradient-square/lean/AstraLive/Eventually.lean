import AstraLive.Basic

open Finset Filter Topology

namespace AstraLive

/- Eliminate C without dividing by t. For a cut with K² ≤ N the resulting
   bound on the unnormalized weight is uniform in the horizon. -/
private theorem smallCutWeight {N K h R t W C : ℝ}
    (hN : 0 < N) (hK : 1 ≤ K) (hhalf : 2*K ≤ N) (hsq : K^2 ≤ N)
    (hh : 1 ≤ h) (hu : h < 2) (hR : R = 1 + 2*N*h) (ht : 8 ≤ t) (hw : 0 ≤ W)
    (ha : h*(N-K+1)*W ≤ R*h*K - (R-(1+h*(K-1)))*C)
    (hb : h*K*t-W ≤ C*t) : W ≤ 8 := by
  have ht0 : 0 < t := by linarith only [ht]
  have hd : R-(1+h*(K-1)) = h*(2*N-K+1) := by rw [hR]; ring
  rw [hd] at ha
  have ha' : (N-K+1)*W ≤ R*K-(2*N-K+1)*C := by
    apply le_of_mul_le_mul_left _ (show 0 < h by linarith only [hh])
    linarith only [ha]
  have hcut : ((N-K+1)*t-(2*N-K+1))*W ≤ K*(1+h*(K-1))*t := by
    rw [hR] at ha'
    linarith only [mul_le_mul_of_nonneg_right ha' ht0.le,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*N-K+1 by linarith only [hhalf, hK])]
  have hbr : N*t/4 ≤ (N-K+1)*t-(2*N-K+1) := by
    linarith only [mul_le_mul_of_nonneg_right hhalf ht0.le,
      mul_le_mul_of_nonneg_left ht hN.le, ht, hK]
  have hk' : 1+h*(K-1) ≤ 2*K := by
    linarith only [mul_le_mul_of_nonneg_right hu.le (sub_nonneg.mpr hK)]
  have hbound : N*t/4*W ≤ 2*N*t := by
    refine (mul_le_mul_of_nonneg_right hbr hw).trans (hcut.trans ?_)
    apply mul_le_mul_of_nonneg_right _ ht0.le
    linarith only [mul_le_mul_of_nonneg_left hk' (show 0 ≤ K by linarith only [hK]), hsq]
  apply le_of_mul_le_mul_left _ (show 0 < N*t/4 by positivity)
  linarith only [hbound]

/- At the square-root cut the geometric factor dominates the rate. -/
private theorem eventualCut (h : ℝ) (hh : 1 ≤ h) (hu : h < 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2048 ≤ (n : ℝ) ∧ ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ n ∧ (k : ℝ)^2 ≤ n ∧
        (1 + 2*(n : ℝ)*h)*(h-1)^k < 1/4 := by
  have hd : h-1 < 1 := by linarith only [hu]
  have hf := tendsto_pow_const_mul_const_pow_of_lt_one 2 (sub_nonneg.mpr hh) hd
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hf.eventually (gt_mem_nhds (show (0 : ℝ) < 1/80 by norm_num)))
  refine ⟨2048 + (K+2)*(K+2), ?_⟩
  intro n hn
  have hn' : 2048 ≤ (n : ℝ) := by exact_mod_cast (show 2048 ≤ n by omega)
  let k := Nat.sqrt n
  have hs : k*k ≤ n := Nat.sqrt_le n
  have hs' : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hk : K+2 ≤ k := by
    by_contra! he
    have hprod := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt he)
    exact (not_le_of_gt hs') (hprod.trans (by omega))
  have hhalf : 2*k ≤ n := (Nat.mul_le_mul_right k (by omega : 2 ≤ k)).trans hs
  refine ⟨hn', k, by omega, hhalf, ?_, ?_⟩
  · rw [sq]
    exact_mod_cast hs
  · have hfour : (n : ℝ) ≤ (2*(k : ℝ))*(2*(k : ℝ)) := by
      exact_mod_cast hs'.le.trans (Nat.mul_self_le_mul_self (show k+1 ≤ 2*k by omega))
    have hrate : 1 + 2*(n : ℝ)*h ≤ 20*(k : ℝ)^2 := by
      linarith only [hn', hfour,
        mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    have hsmall : (k : ℝ)^2 * (h-1)^k < 1/80 := hK k (by omega)
    linarith only [hsmall, mul_le_mul_of_nonneg_right hrate (pow_nonneg (sub_nonneg.mpr hh) k)]

theorem eventualBound (h : ℝ) (hh : 1 ≤ h) (hu : h < 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (R t m : ℝ) (w : ℕ → ℕ → ℝ),
      R = 1 + 2 * (n : ℝ) * h → 0 ≤ t → t ≤ R →
      (∀ i j, 0 ≤ w i j) → t^2 = R + 2 * weight n n w →
      (1-m)^2 + R * (1-h)^(2*n) = 1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        |t * (1-m)| ≤ 2 * weight n k w + 2 * weight n n w * (h-1)^k) →
      estimates n h R t w → False := by
  obtain ⟨N, hN⟩ := eventualCut h hh hu
  refine ⟨N, ?_⟩
  intro n hn R t m w hR ht htR hw ht2 hquad htail hest
  obtain ⟨hn', k, hk, hhalf, hsq, hsmall⟩ := hN n hn
  rw [← hR] at hsmall
  have hkn : k ≤ n := by omega
  have hw' (j : ℕ) : 0 ≤ weight n j w := by
    unfold weight
    exact sum_nonneg fun i _ => hw n i
  have hR' : 4096 ≤ R := by
    linarith only [hn', hR, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  have ht' : 64 ≤ t := by
    by_contra! he
    linarith only [ht2, hR', hw' n, he, mul_le_mul_of_nonneg_left he.le ht]
  have ht0 : 0 < t := by linarith only [ht']
  obtain ⟨C, ha, hb⟩ := hest k hk hkn
  have hprefix : weight n k w ≤ 8 :=
    smallCutWeight (by linarith only [hn'] : 0 < (n : ℝ))
      (by exact_mod_cast hk : 1 ≤ (k : ℝ)) (by exact_mod_cast hhalf) hsq
      hh hu hR (by linarith only [ht']) (hw' k) ha hb
  have htotal : 2 * weight n n w ≤ t*R := by
    linarith only [ht2, hR', mul_le_mul_of_nonneg_left htR ht]
  have hd := sub_nonneg.mpr hh
  have hm : |1-m| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ ht0
    have hbnd := htail k hk hkn
    rw [abs_mul, abs_of_nonneg ht] at hbnd
    linarith only [hbnd, hprefix, ht',
      mul_le_mul_of_nonneg_right htotal (pow_nonneg hd k),
      mul_le_mul_of_nonneg_left hsmall.le ht]
  have hp : (1-h)^(2*n) = (h-1)^(2*n) := by
    rw [pow_mul, pow_mul, show (1-h)^2 = (h-1)^2 by ring]
  rw [hp] at hquad
  have hp' : (h-1)^(2*n) ≤ (h-1)^k :=
    pow_le_pow_of_le_one hd (by linarith only [hu]) (by omega)
  have hm2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hm2
  linarith only [hquad, hm2, hsmall, mul_le_mul_of_nonneg_left hp' (ht.trans htR)]

end AstraLive
