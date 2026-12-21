import AstraLive.HitModel
import AstraLive.Weights

open Finset RangeTest
namespace SparseHits

namespace ThresholdAux
variable (g : Gates) (R L : ℕ)

theorem keep_sub : g.keep L ⊆ g.I := by
  classical
  exact filter_subset _ _

theorem mean_nn : 0 ≤ g.mean g.I :=
  sum_nonneg fun _ _ => prob_nn g.lo _

/-- Charge a discarded hit to a heavy subset. Summing over all such
subsets counts each entry's intensity at most once per subset. -/
theorem deletion (hr : ∀ i ∈ g.I, (g.B i).card ≤ R) :
    L * g.discarded L ≤ (2:ℝ)^R * g.mean g.I := by
  classical
  let D := g.U.powerset.filter (fun S => (L:ℝ) * prob g.p S < g.ext S)
  have cover (x : Finset ℕ) :
      (if g.count g.I x = g.count (g.keep L) x then (0:ℝ) else 1) ≤
        ∑ S ∈ D, hit S x := by
    split
    · exact sum_nonneg fun S _ => hit_nn S x
    next h =>
      have bad : ∃ i ∈ g.I, g.B i ⊆ x ∧ i ∉ g.keep L := by
        by_contra! hn
        apply h
        unfold Gates.count
        exact (sum_subset (keep_sub g L) (fun i hi hk =>
          ite_eq_right (fun hix => hk (hn i hi hix)))).symm
      obtain ⟨i, hi, hitx, hd⟩ := bad
      have fail : ¬ ∀ S ⊆ g.B i, S.Nonempty → g.ext S ≤ L * prob g.p S := by
        exact fun H => hd (mem_filter.mpr ⟨hi,H⟩)
      push Not at fail
      obtain ⟨S, hS, _, hheavy⟩ := fail
      have hD : S ∈ D := mem_filter.mpr
        ⟨mem_powerset.mpr (hS.trans (g.sub i hi)), hheavy⟩
      have hhit : hit S x = 1 := ite_eq_left (hS.trans hitx)
      exact hhit.symm.le.trans (single_le_sum (fun T _ => hit_nn T x) hD)
  have hd : g.discarded L ≤ ∑ S ∈ D, prob g.p S := by
    refine (avg_mono g.lo g.hi (U := g.U) cover).trans ?_
    rw [avg_sum]
    exact sum_le_sum fun S hS =>
      (avg_hit (mem_powerset.mp (mem_filter.mp hS).1) g.p).le
  calc
    _ ≤ (L:ℝ) * ∑ S ∈ D, prob g.p S :=
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ ≤ ∑ S ∈ D, g.ext S := by
      rw [mul_sum]
      exact sum_le_sum fun S hS => (mem_filter.mp hS).2.le
    _ = ∑ i ∈ g.I, ∑ S ∈ D with S ⊆ g.B i, g.q i := by
      simp only [Gates.ext, sum_filter]
      rw [sum_comm]
    _ ≤ _ := by
      rw [Gates.mean, mul_sum]
      refine sum_le_sum ?_
      intro i hi
      have hsub : D.filter (fun S => S ⊆ g.B i) ⊆ (g.B i).powerset :=
        fun _ h => mem_powerset.mpr (mem_filter.mp h).2
      have hc := card_le_card hsub
      rw [card_powerset] at hc
      have hn := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hr i hi))
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (prob_nn g.lo _)

/-- Group the next hit by its exact intersection with the exposed set.
Factoring out the probability of A \ S avoids division by a possibly zero gate. -/
theorem fiber (A S : Finset ℕ) (hS : S ⊆ A) :
    (∑ i ∈ g.keep L with A ∩ g.B i = S, prob g.p (A ∪ g.B i)) ≤
      prob g.p A * ((if S = ∅ then g.mean g.I else 0) + L) := by
  classical
  let J := (g.keep L).filter (fun i => A ∩ g.B i = S)
  have sub : J ⊆ g.I.filter (fun i => S ⊆ g.B i) := by
    intro i hi
    obtain ⟨hk, he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨keep_sub g L hk, he ▸ inter_subset_right⟩
  have sumq : (∑ i ∈ J, g.q i) ≤ g.ext S :=
    sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => prob_nn g.lo _)
  have weight : (∑ i ∈ J, g.q i) ≤
      prob g.p S * ((if S = ∅ then g.mean g.I else 0) + L) := by
    by_cases h : S = ∅
    · subst S
      refine sumq.trans ?_
      simp [Gates.ext, Gates.mean, prob]
    · rw [ite_eq_right h, zero_add, mul_comm]
      by_cases hn : J.Nonempty
      · obtain ⟨i, hi⟩ := hn
        exact sumq.trans ((mem_filter.mp (mem_filter.mp hi).1).2 S
          (mem_filter.mp (sub hi)).2 (nonempty_iff_ne_empty.mpr h))
      · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) (prob_nn g.lo _)
  calc
    _ = prob g.p (A \ S) * ∑ i ∈ J, g.q i := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i hi
      rw [← (mem_filter.mp hi).2, sdiff_inter_self_left]
      have h : g.B i ⊆ A ∪ g.B i := subset_union_right
      simpa only [Gates.q, prob, union_sdiff_right] using (prod_sdiff (f := g.p) h).symm
    _ ≤ prob g.p (A \ S) * (prob g.p S *
          ((if S = ∅ then g.mean g.I else 0) + L)) :=
      mul_le_mul_of_nonneg_left weight (prob_nn g.lo _)
    _ = _ := by rw [← mul_assoc, show prob g.p (A \ S) * prob g.p S = prob g.p A
                    from prod_sdiff hS]

theorem extend (A : Finset ℕ) (hA : A.card ≤ 2*R) :
    (∑ i ∈ g.keep L, prob g.p (A ∪ g.B i)) ≤
      prob g.p A * (g.mean g.I + (2:ℝ)^(2*R)*L) := by
  have maps : ∀ i ∈ g.keep L, A ∩ g.B i ∈ A.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_left
  rw [← sum_fiberwise_of_maps_to (g := fun i => A ∩ g.B i) maps]
  refine (sum_le_sum (fun S h => fiber g L A S (mem_powerset.mp h))).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (empty_mem_powerset A),
    sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hA)
      (Nat.cast_nonneg _)) _) (prob_nn g.lo _)

end ThresholdAux

open ThresholdAux

/-- Expand the cube as ordered triples of hits, including repetitions. -/
private theorem cube (g : Gates) (J : Finset ℕ) (hj : J ⊆ g.I) :
    g.moment J 3 = ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J,
      prob g.p (g.B i ∪ g.B j ∪ g.B k) := by
  have expand (x : Finset ℕ) :
      (g.count J x : ℝ)^3 =
        ∑ i ∈ J, ∑ j ∈ J, ∑ k ∈ J, hit (g.B i ∪ g.B j ∪ g.B k) x := by
    have cnt : (g.count J x : ℝ) = ∑ i ∈ J, hit (g.B i) x := by
      simp [Gates.count, hit]
    rw [cnt, pow_succ, pow_two]
    simp only [hit_union, sum_mul, mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  unfold Gates.moment
  simp_rw [expand, avg_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj' => sum_congr rfl fun k hk => ?_
  exact avg_hit (union_subset (union_subset (g.sub i (hj hi)) (g.sub j (hj hj')))
    (g.sub k (hj hk))) g.p

theorem threshold (g : Gates) (R L : ℕ)
    (hr : ∀ i ∈ g.I, (g.B i).card ≤ R) :
    L * g.discarded L ≤ (2:ℝ)^R * g.mean g.I ∧
    g.moment (g.keep L) 3 ≤
      g.mean g.I * (g.mean g.I + (2:ℝ)^(2*R) * L)^2 := by
  refine ⟨deletion g R L hr, ?_⟩
  let C := g.mean g.I + (2:ℝ)^(2*R) * L
  have hC : 0 ≤ C := add_nonneg (mean_nn g) (by positivity)
  have hs := keep_sub g L
  rw [cube g _ hs]
  calc
    _ ≤ ∑ i ∈ g.keep L, g.q i * C^2 := by
      refine sum_le_sum ?_
      intro i hi
      have hri := hr i (hs hi)
      calc
        _ ≤ ∑ j ∈ g.keep L, prob g.p (g.B i ∪ g.B j) * C := by
          refine sum_le_sum ?_
          intro j hj
          have hrj := hr j (hs hj)
          exact extend g R L _ ((card_union_le _ _).trans (by omega))
        _ = (∑ j ∈ g.keep L, prob g.p (g.B i ∪ g.B j)) * C := (sum_mul _ _ _).symm
        _ ≤ (g.q i * C) * C :=
          mul_le_mul_of_nonneg_right (extend g R L (g.B i) (by omega)) hC
        _ = g.q i * C^2 := by rw [pow_two, mul_assoc]
    _ = (∑ i ∈ g.keep L, g.q i) * C^2 := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => prob_nn g.lo _)) (sq_nonneg C)

end SparseHits
