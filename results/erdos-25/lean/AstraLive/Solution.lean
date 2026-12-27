import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem Erdos25PrimeCut.weighted_cut
    (N Q S : Finset ℕ) (q a s : ℕ → ℕ) (w H g : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hS : ∀ d ∈ S, 0 < d ∧ 0 ≤ H d)
    (hQ : ∀ m ∈ Q, 0 < m ∧ s m ∈ S ∧ s m ∣ m)
    (hN : ∀ n ∈ N, q n ∈ Q ∧ q n ≤ n ∧ n % q n = a (q n) % q n)
    (hw : ∀ n ∈ N, 0 ≤ w n ∧ 0 ≤ g n)
    (hcost : ∀ m ∈ Q, (∑ n ∈ N.filter (fun n => q n = m), w n) ≤ B / (m : ℝ))
    (hcut : ∀ n ∈ N,
      (∑ m ∈ Q.filter (fun m =>
        s m = s (q n) ∧ a m % s (q n) = n % s (q n)),
        (s (q n) : ℝ) / (m : ℝ)) ≤ H (s (q n)) * g n) :
    (∑ n ∈ N, w n) ^ 2 ≤ (B * ∑ d ∈ S, H d) * (∑ n ∈ N, w n * g n) := by
  let D (n : ℕ) := s (q n)
  let row (d : ℕ) := N.filter fun n => D n = d
  let cell (d b : ℕ) := (row d).filter fun n => n % d = b
  let W (F : Finset ℕ) := ∑ n ∈ F, w n
  let V (F : Finset ℕ) := ∑ n ∈ F, w n * g n
  have hrow (n : ℕ) (hn : n ∈ N) : D n ∈ S := (hQ _ (hN n hn).1).2.1
  have hne (d b n : ℕ) (hn : n ∈ cell d b) :
      n ∈ N ∧ D n = d ∧ n % d = b := by
    obtain ⟨hn,he⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2,he⟩
  have hpoint (d b : ℕ) (n : ℕ) (hn : n ∈ cell d b) :
      (d : ℝ) * W (cell d b) ≤ B * H d * g n := by
    obtain ⟨hnN,hD,hmod⟩ := hne d b n hn
    let L := Q.filter fun m => s m = d ∧ a m % d = b
    have hc : (∑ m ∈ L, (d : ℝ) / (m : ℝ)) ≤ H d * g n := by
      have h := hcut n hnN
      change (∑ m ∈ Q.filter (fun m => s m = D n ∧ a m % D n = n % D n),
        (D n : ℝ) / (m : ℝ)) ≤ H (D n) * g n at h
      rwa [hD,hmod] at h
    have hlabels (k : ℕ) (hk : k ∈ cell d b) : q k ∈ L := by
      obtain ⟨hkN,hDk,hkmod⟩ := hne d b k hk
      obtain ⟨hq,_,he⟩ := hN k hkN
      have hdv : d ∣ q k := by rw [← hDk]; exact (hQ _ hq).2.2
      have hres : k % d = a (q k) % d := Nat.ModEq.of_dvd hdv he
      exact Finset.mem_filter.mpr ⟨hq,hDk,hres.symm.trans hkmod⟩
    have hp : W (cell d b) ≤ ∑ m ∈ L, B / (m : ℝ) := by
      unfold W
      rw [← Finset.sum_fiberwise_of_maps_to (g := q) hlabels w]
      refine Finset.sum_le_sum fun m hm => le_trans ?_ (hcost _ (Finset.mem_filter.mp hm).1)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨(hne _ _ _ hk).1,he⟩
      · exact fun k hk _ => (hw k (Finset.mem_filter.mp hk).1).1
    calc
      _ ≤ (d : ℝ) * ∑ m ∈ L, B / (m : ℝ) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = B * ∑ m ∈ L, (d : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc hB
  have hcell (d b : ℕ) : (d : ℝ) * W (cell d b)^2 ≤ B * H d * V (cell d b) := by
    calc
      _ = ((d : ℝ) * W (cell d b)) * (∑ n ∈ cell d b, w n) := by unfold W; ring
      _ ≤ _ := by
        unfold V
        conv_rhs => rw [Finset.mul_sum]
        conv_lhs => rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro n hn
        exact (mul_le_mul_of_nonneg_right (hpoint d b n hn)
          (hw _ (hne _ _ _ hn).1).1).trans_eq (by ring)
  have hsq (d : ℕ) (hd : d ∈ S) : W (row d)^2 ≤ (B * H d) * V (row d) := by
    have hmap : ∀ n ∈ row d, n % d ∈ Finset.range d :=
      fun n _ => Finset.mem_range.mpr (Nat.mod_lt _ (hS _ hd).1)
    have hs : (∑ b ∈ Finset.range d, W (cell d b)) = W (row d) :=
      Finset.sum_fiberwise_of_maps_to (g := fun n => n % d) hmap w
    have ht : (∑ b ∈ Finset.range d, V (cell d b)) = V (row d) :=
      Finset.sum_fiberwise_of_maps_to (g := fun n => n % d) hmap (fun n => w n * g n)
    rw [← hs,← ht]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range d)
      (r := fun b => W (cell d b)) (f := fun _ => (1 : ℝ)) (g := fun b => W (cell d b)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun b _ => by simp)
    refine hcs.trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hcell d b
  have hs : (∑ d ∈ S, W (row d)) = ∑ n ∈ N, w n :=
    Finset.sum_fiberwise_of_maps_to (g := D) hrow w
  have ht : (∑ d ∈ S, V (row d)) = ∑ n ∈ N, w n * g n :=
    Finset.sum_fiberwise_of_maps_to (g := D) hrow (fun n => w n * g n)
  have factor : B * (∑ d ∈ S, H d) = ∑ d ∈ S, B * H d := Finset.mul_sum _ _ _
  rw [← hs,← ht,factor]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S _ _ hsq
  · exact fun d hd => mul_nonneg hB (hS _ hd).2
  · intro d _
    apply Finset.sum_nonneg
    intro n hn
    exact mul_nonneg (hw n (Finset.mem_filter.mp hn).1).1 (hw n (Finset.mem_filter.mp hn).1).2
