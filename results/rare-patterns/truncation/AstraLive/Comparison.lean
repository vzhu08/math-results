import AstraLive.Clip
import AstraLive.Weights

open Finset RangeTest
namespace SparseHits

namespace CompareAux

variable (s : Sample) (J : Finset ℕ)

theorem bad_le (a : ℕ) : s.badCount J a ≤ s.count J (s.gates a) := by
  refine sum_le_sum ?_
  intro i _
  by_cases h : s.B i ⊆ s.gates a <;> simp [h]
  split <;> simp

theorem count_bad_le (hJ : J ⊆ s.I) (a : ℕ) :
    s.count J (s.gates a) + s.badCount J a ≤ s.T a := by
  unfold Gates.count Sample.badCount Sample.T
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hJ (fun i _ _ => Nat.zero_le _))
  refine sum_le_sum ?_
  intro i hi
  by_cases h : s.B i ⊆ s.gates a
  · have hp := s.pos a i (hJ hi) h
    simp only [h, true_and, ite_true]
    split <;> omega
  · simp [h]

/-- With no deleted hits and no retained mark above one, the counts agree. -/
theorem exact_count (hJ : J ⊆ s.I) (a : ℕ)
    (h : s.count s.I (s.gates a) = s.count J (s.gates a))
    (hb : s.badCount J a = 0) :
    s.T a = s.count J (s.gates a) := by
  rw [← h]
  refine sum_congr rfl ?_
  intro i hi
  by_cases hx : s.B i ⊆ s.gates a
  · have hij : i ∈ J := by
      by_contra hn
      have hc : s.count (insert i J) (s.gates a) ≤ s.count s.I (s.gates a) :=
        sum_le_sum_of_subset_of_nonneg (insert_subset hi hJ) (fun _ _ _ => Nat.zero_le _)
      rw [h] at hc
      simp [Gates.count, sum_insert hn, hx] at hc
    have hle : (if s.B i ⊆ s.gates a ∧ 1 < s.Z a i then 1 else 0) ≤ s.badCount J a :=
      single_le_sum (f := fun j => if s.B j ⊆ s.gates a ∧ 1 < s.Z a j then 1 else 0)
        (fun _ _ => Nat.zero_le _) hij
    rw [hb] at hle
    have hp := s.pos a i hi hx
    simp [hx] at hle ⊢
    omega
  · simp [hx]

theorem hasMean (hJ : J ⊆ s.I) :
    HasSum (fun a => s.w a * (s.count J (s.gates a) : ℝ)) (s.mean J) := by
  have he : s.mean J = avg s.U s.p (fun x => (s.count J x : ℝ)) := by
    have cnt (x) : (s.count J x : ℝ) = ∑ i ∈ J, hit (s.B i) x := by
      simp [Gates.count, hit]
    simp_rw [cnt, avg_sum]
    exact (sum_congr rfl fun i hi => avg_hit (s.sub i (hJ hi)) s.p).symm
  rw [he]
  exact s.marginal _

theorem hasBad (hJ : J ⊆ s.I) :
    HasSum (fun a => s.w a * (s.badCount J a : ℝ)) (s.bad J) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun a => mul_nonneg (s.nonneg a) (Nat.cast_nonneg _))
    (fun a => mul_le_mul_of_nonneg_left ?_ (s.nonneg a)) (hasMean s J hJ).summable
  exact_mod_cast bad_le s J a

theorem hasPmf (k : ℕ) :
    HasSum (fun a => s.w a * (if s.T a = k then (1:ℝ) else 0)) (s.pmf k) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ s.total.summable
  · intro a
    split <;> simp [s.nonneg a]
  · intro a
    split <;> simp [s.nonneg a]

theorem hasClip (K p : ℕ) :
    HasSum (fun a => s.w a * (min (s.T a) K : ℕ)^p) (clip s.pmf K p) := by
  have hf := hasSum_sum (s := range K)
    (fun k _ => (hasPmf s k).mul_left ((k:ℝ)^p - (K:ℝ)^p))
  have hs := (s.total.mul_left ((K:ℝ)^p)).add hf
  rw [mul_one] at hs
  refine hs.congr_fun ?_
  intro a
  simp only [mul_ite, mul_zero, mul_one, sum_ite_eq, mem_range]
  by_cases ht : s.T a < K
  · rw [ite_eq_left ht, min_eq_left ht.le]
    ring
  · rw [ite_eq_right ht, min_eq_right (le_of_not_gt ht)]
    ring

theorem hasMass (k : ℕ) :
    HasSum (fun a => s.w a * (if s.count J (s.gates a) = k then 1 else 0)) (s.mass J k) :=
  s.marginal (fun x => if s.count J x = k then 1 else 0)

theorem hasDiscard (L : ℕ) :
    HasSum (fun a => s.w a *
      (if s.count s.I (s.gates a) = s.count (s.keep L) (s.gates a) then 0 else 1))
      (s.discarded L) :=
  s.marginal (fun x => if s.count s.I x = s.count (s.keep L) x then 0 else 1)

theorem mass_sum (K : ℕ) : (∑ k ∈ range K, s.mass J k) ≤ 1 := by
  unfold Gates.mass
  rw [← avg_sum, ← avg_one s.U s.p]
  apply avg_mono s.lo s.hi
  intro x
  rw [sum_ite_eq]
  split <;> simp [avg_one]

theorem at_zero (L : ℕ) (hj : s.keep L ⊆ s.I) :
    s.mass (s.keep L) 0 ≤ s.pmf 0 + s.discarded L := by
  refine hasSum_le ?_ (hasMass s _ 0) ((hasPmf s 0).add (hasDiscard s L))
  intro a
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (s.nonneg a)
  by_cases he : s.count s.I (s.gates a) = s.count (s.keep L) (s.gates a)
  · by_cases hz : s.count (s.keep L) (s.gates a) = 0
    · have hb := Nat.eq_zero_of_le_zero ((bad_le s _ a).trans_eq hz)
      simp [he, hz, exact_count s _ hj a he hb]
    · simp [he, hz]
      split <;> simp
  · rw [ite_eq_right he]
    split_ifs <;> norm_num

theorem at_k (L : ℕ) (hj : s.keep L ⊆ s.I) (k : ℕ) :
    |s.mass (s.keep L) k - s.pmf k| ≤ s.bad (s.keep L) + s.discarded L := by
  have h (a : ℕ) :
      |s.w a * (if s.count (s.keep L) (s.gates a) = k then 1 else 0) -
       s.w a * (if s.T a = k then 1 else 0)| ≤
        s.w a * (s.badCount (s.keep L) a : ℝ) +
        s.w a * (if s.count s.I (s.gates a) = s.count (s.keep L) (s.gates a) then 0 else 1) := by
    rw [← mul_sub, ← mul_add, abs_mul, abs_of_nonneg (s.nonneg a)]
    apply mul_le_mul_of_nonneg_left _ (s.nonneg a)
    have one : |(if s.count (s.keep L) (s.gates a) = k then (1:ℝ) else 0) -
        (if s.T a = k then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
    by_cases he : s.count s.I (s.gates a) = s.count (s.keep L) (s.gates a)
    · rw [ite_eq_left he]
      by_cases hb : s.badCount (s.keep L) a = 0
      · simp [exact_count s _ hj a he hb, hb]
      · rw [add_zero]
        exact one.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb)
    · rw [ite_eq_right he]
      exact one.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hd := (hasBad s _ hj).add (hasDiscard s L)
  have hm := hasMass s (s.keep L) k
  have hp := hasPmf s k
  exact abs_sub_le_iff.mpr
    ⟨hasSum_le (fun a => (abs_sub_le_iff.mp (h a)).1) (hm.sub hp) hd,
     hasSum_le (fun a => (abs_sub_le_iff.mp (h a)).2) (hp.sub hm) hd⟩

/-- Clipping loses at most a cubic tail, even when individual marks are unbounded. -/
theorem truncate (H B T K : ℕ) (hB : B ≤ H) (hT : H + B ≤ T) (hK : 0 < K) :
    (H:ℝ) + B ≤ (min T K : ℕ) ^ 1 + 8 / (K:ℝ) * H ^ 3 ∧
    (H:ℝ) ^ 2 ≤ (min T K : ℕ) ^ 2 + 8 / (K:ℝ) * H ^ 3 := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hnn : (0:ℝ) ≤ 8 / (K:ℝ) * H ^ 3 := by positivity
  constructor
  · by_cases h : H + B ≤ K
    · refine le_add_of_le_of_nonneg ?_ hnn
      rw [pow_one]
      exact_mod_cast (le_min hT h)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      have h1 : 1 ≤ H := by omega
      have hk' : K ≤ 2 * H := by omega
      have hb' : H + B ≤ 2 * H := by omega
      have hc : (H + B) * K ≤ 8 * H^3 := by
        have ht := Nat.mul_le_mul hb' hk'
        nlinarith [Nat.pow_le_pow_right h1 (show 2 ≤ 3 by decide)]
      exact_mod_cast hc
  · by_cases h : H ≤ K
    · refine le_add_of_le_of_nonneg ?_ hnn
      have hp : H ≤ min T K := le_min (by omega) h
      exact_mod_cast Nat.pow_le_pow_left hp 2
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      have hc : H^2 * K ≤ 8 * H^3 := by
        nlinarith [Nat.mul_le_mul_left (H^2) (le_of_not_ge h)]
      exact_mod_cast hc

theorem hasTail (K : ℕ) :
    HasSum (fun a => (8 / (K:ℝ)) * (s.w a * (s.count J (s.gates a) : ℝ)^3))
      (8 * s.moment J 3 / K) := by
  rw [show 8 * s.moment J 3 / K = (8 / (K:ℝ)) * s.moment J 3 by ring]
  exact (s.marginal (fun x => (s.count J x : ℝ)^3)).mul_left _

end CompareAux

open CompareAux

theorem comparison (s : Sample) (L : ℕ) :
    let J := s.keep L
    0 ≤ s.bad J ∧ 0 ≤ s.discarded L ∧
    s.mass J 0 ≤ s.pmf 0 + s.discarded L ∧
    (∀ k, |s.mass J k - s.pmf k| ≤ s.bad J + s.discarded L) ∧
    (∀ K : ℕ, (∑ k ∈ range K, s.mass J k) ≤ 1) ∧
    ∀ K : ℕ, 0 < K →
      s.mean J + s.bad J ≤ clip s.pmf K 1 + 8 * s.moment J 3 / K ∧
      s.moment J 2 ≤ clip s.pmf K 2 + 8 * s.moment J 3 / K := by
  let J := s.keep L
  have hj : J ⊆ s.I := by
    classical
    exact filter_subset _ _
  refine ⟨tsum_nonneg (fun a => mul_nonneg (s.nonneg a) (Nat.cast_nonneg _)),
    avg_nn s.lo s.hi ?_, at_zero s L hj, at_k s L hj, mass_sum s J, ?_⟩
  · intro x
    split <;> simp
  intro K hK
  have hw (a : ℕ) := truncate _ _ _ K (bad_le s J a) (count_bad_le s J hj a) hK
  constructor
  · refine hasSum_le ?_ ((hasMean s J hj).add (hasBad s J hj))
      ((hasClip s K 1).add (hasTail s J K))
    intro a
    rw [mul_left_comm (8 / (K:ℝ)), ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hw a).1 (s.nonneg a)
  · refine hasSum_le ?_ (s.marginal (fun x => (s.count J x : ℝ)^2))
      ((hasClip s K 2).add (hasTail s J K))
    intro a
    rw [mul_left_comm (8 / (K:ℝ)), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hw a).2 (s.nonneg a)

end SparseHits
