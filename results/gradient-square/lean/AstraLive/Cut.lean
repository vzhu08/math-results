import AstraLive.Basic

open Finset
namespace AstraLive
namespace CutAux

noncomputable def path (h : ℝ) (k i : ℕ) : ℝ :=
  cut k i + h * (min i k : ℕ)

theorem cutAt {k i : ℕ} (hki : k ≤ i) : cut k i = 0 :=
  if_neg (not_lt.mpr hki)

theorem pathAt (h : ℝ) {k i : ℕ} (hki : k ≤ i) : path h k i = h * k := by
  rw [path, cutAt hki, min_eq_right hki, zero_add]

theorem pathTrace (n k : ℕ) (h : ℝ) : Trace n h (cut k) (path h k) := by
  refine ⟨by simp [path], ?_⟩
  intro i _
  unfold path
  by_cases hik : i < k
  · rw [min_eq_left (le_of_lt hik), min_eq_left (show i+1 ≤ k from hik),
        show cut k i = 1 from if_pos hik, Nat.cast_add, Nat.cast_one]
    ring
  · have hki := le_of_not_gt hik
    rw [min_eq_right hki, min_eq_right (Nat.le_succ_of_le hki), cutAt hki]
    ring

theorem onesTrace (n : ℕ) (h : ℝ) :
    Trace n h (fun _ => 1) (fun i => 1 + h * (i : ℝ)) := by
  refine ⟨by simp, ?_⟩
  intro i _
  push_cast
  ring

theorem lastTrace (n : ℕ) (h : ℝ) : Trace n h (last n) (last n) := by
  refine ⟨rfl, ?_⟩
  intro i hi
  rw [show last n i = 0 from if_neg (ne_of_lt hi)]
  ring

/- The marker extracts precisely the prefix of the terminal row. -/
noncomputable def marker (n k : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i = n then (if j < k then w i j else 0) else 0

theorem markerSum {n k : ℕ} (hkn : k ≤ n) (w : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), marker n k w i j) = weight n k w := by
  rw [Finset.sum_eq_single_of_mem n (show n ∈ range (n+1) by simp)]
  · simp only [marker, if_pos (rfl : n = n)]
    symm
    unfold weight
    calc
      _ = ∑ j ∈ range k, (if j < k then w n j else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [if_pos (Finset.mem_range.mp hj)]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hkn))
        intro j _ hj
        exact if_neg (by simpa only [Finset.mem_range] using hj)
  · intro i _ hi
    simp [marker, hi]

variable {n k : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

noncomputable def edge (h : ℝ) (k : ℕ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  w i j * ((cut k i - cut k j) * (h * ((i : ℝ) - k + 1)))

theorem balance (d : Data n h R c w) (hkn : k ≤ n) :
    (R - (1 + h * ((k : ℝ) - 1))) * mass n c (cut k) =
      R * h * k + ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), edge h k w i j := by
  have p := d.polar (fun _ => 1) (fun i => 1 + h * (i : ℝ)) (cut k) (path h k)
    (1 + h * ((k : ℝ) - 1)) 0 (onesTrace n h) (pathTrace n k h)
  have shift (i : ℕ) : 1 + h * (i : ℝ) - (1 + h * ((k : ℝ) - 1)) =
      h * ((i : ℝ) - k + 1) := by ring
  simp only [d.total, pathAt h hkn, cutAt hkn, sub_self, zero_mul, zero_add, shift] at p
  unfold edge
  linear_combination p

theorem upper (d : Data n h R c w) (hh : 1 ≤ h) (hkn : k ≤ n) :
    h * ((n : ℝ) - k + 1) * weight n k w ≤
      R * h * k - (R - (1 + h * ((k : ℝ) - 1))) * mass n c (cut k) := by
  have hh0 : 0 ≤ h := le_trans zero_le_one hh
  have e : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), edge h k w i j) ≤
      -(h * ((n : ℝ) - k + 1)) * weight n k w := by
    rw [← markerSum hkn w, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hin : i = n
    · subst i
      apply le_of_eq
      by_cases hjk : j < k <;> simp [edge, marker, cut, not_lt.mpr hkn, hjk] <;> ring
    simp only [marker, if_neg hin, mul_zero, edge]
    apply mul_nonpos_of_nonneg_of_nonpos (d.wp i j)
    by_cases hik : i < k
    · have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k from hik)
      have hz : 0 ≤ cut k i - cut k j := by
        by_cases hjk : j < k <;> simp [cut, hik, hjk]
      exact mul_nonpos_of_nonneg_of_nonpos hz (mul_nonpos_of_nonneg_of_nonpos hh0 (by linarith))
    · have hi : (k : ℝ) ≤ i := by exact_mod_cast (le_of_not_gt hik)
      have hz : cut k i - cut k j ≤ 0 := by
        by_cases hjk : j < k <;> simp [cut, hik, hjk]
      exact mul_nonpos_of_nonpos_of_nonneg hz (mul_nonneg hh0 (by linarith))
  linear_combination (balance d hkn) + e

theorem pathLe (hh : 1 ≤ h) (k i : ℕ) : path h k i ≤ h * k := by
  by_cases hik : i < k
  · have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k from hik)
    rw [path, min_eq_left (le_of_lt hik), show cut k i = 1 from if_pos hik]
    linarith only [hh, mul_le_mul_of_nonneg_left hi (le_trans zero_le_one hh)]
  · exact le_of_eq (pathAt h (le_of_not_gt hik))

theorem lower (d : Data n h R c w) (hh : 1 ≤ h) (hkn : k ≤ n) :
    h * k * c n - weight n k w ≤ mass n c (cut k) * c n := by
  have p := d.polar (cut k) (path h k) (last n) (last n) (h * k) 0
    (pathTrace n k h) (lastTrace n h)
  have hm : mass n c (last n) = c n := by simp [mass, last, mul_ite]
  rw [hm, pathAt h hkn, cutAt hkn, show last n n = 1 from if_pos rfl] at p
  have e : -weight n k w ≤
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), w i j *
        ((cut k i - cut k j) * (last n i - 0) +
          (last n i - last n j) * (path h k i - h * k)) := by
    rw [← markerSum hkn w, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum ?_
    intro j _
    by_cases hin : i = n
    · subst i
      rw [pathAt h hkn]
      by_cases hjk : j < k <;> simp [marker, last, cut, not_lt.mpr hkn, hjk]
    simp only [marker, if_neg hin, neg_zero]
    apply mul_nonneg (d.wp i j)
    rw [show last n i = 0 from if_neg hin, sub_zero, mul_zero, zero_add]
    have hj : 0 ≤ last n j := by unfold last; split <;> norm_num
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hj) (sub_nonpos.mpr (pathLe hh k i))
  linear_combination e - p

end CutAux

theorem cutBound {n : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (d : Data n h R c w) (hh : 1 ≤ h) :
    estimates n h R (c n) w := by
  intro k _ hkn
  exact ⟨mass n c (cut k), CutAux.upper d hh hkn, CutAux.lower d hh hkn⟩

theorem cutOne {n : ℕ} {h R : ℝ} {c : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (d : Data n h R c w) (hn : 1 ≤ n) :
    (R-1)*c 0 = R*h - h * ∑ i ∈ range (n+1), (i:ℝ)*w i 0 := by
  have p := CutAux.balance d hn
  have hc : mass n c (cut 1) = c 0 := by simp [mass, cut, Nat.lt_one_iff, mul_ite]
  have he : (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), CutAux.edge h 1 w i j) =
      -h * ∑ i ∈ range (n+1), (i : ℝ) * w i 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i = 0
    · subst i
      simp [CutAux.edge]
    rw [Finset.sum_eq_single_of_mem 0 (show 0 ∈ range (n+1) by simp)]
    · simp [CutAux.edge, cut, Nat.lt_one_iff, hi] <;> ring
    · intro j _ hj
      simp [CutAux.edge, cut, Nat.lt_one_iff, hi, hj]
  rw [hc, he, Nat.cast_one] at p
  linear_combination p

end AstraLive
