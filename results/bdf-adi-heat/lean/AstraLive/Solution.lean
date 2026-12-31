import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

set_option maxHeartbeats 1200000 in
theorem BdfAdi.noUniformHistoryBound
    (s : ℕ) (hs : 3 ≤ s ∧ s ≤ 6)
    (b : ℝ) (hb : 0 < b) (a : ℕ → ℝ)
    (J : ℕ) (C : ℝ) (M K : ℕ) :
    ∃ N k : ℕ, M < N ∧ J < N ∧ K < k ∧
      ∃ u : ℕ → ℝ, (∀ i < s, u i = (i : ℝ)) ∧
        (∀ n : ℕ, s ≤ n →
          let d := b * (k : ℝ)^2 / N
          (1 + d)^2 * u n =
            ∑ j ∈ Finset.range s,
              (a j + d^2 * ((-1 : ℝ)^j * ((s - 1).choose (j + 1) : ℝ))) *
                u (n - 1 - j)) ∧
        C * (∑ j ∈ Finset.range (J + 1), |u j|) < |u N| := by
  obtain ⟨hs3, hs6⟩ := hs
  let e (j : ℕ) : ℝ := (-1 : ℝ)^j * ((s - 1).choose (j + 1) : ℝ)
  have hlin (n : ℕ) (hn : s ≤ n) :
      (∑ j ∈ Finset.range s, e j * ((n - 1 - j : ℕ) : ℝ)) = n := by
    calc
      _ = ∑ j ∈ Finset.range s, e j * ((n : ℝ) - 1 - j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjs := Finset.mem_range.mp hj
        rw [Nat.cast_sub (show j ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
          Nat.cast_one]
      _ = (n : ℝ) := by
        dsimp [e]
        interval_cases s <;> norm_num [Finset.sum_range_succ, Nat.choose] <;> ring
  let H := C * (∑ j ∈ Finset.range (J + 1), |(j : ℝ)|)
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact (eventually_ge_atTop n).mono fun k hk => hn.le.trans (Nat.cast_le.mpr hk)
  obtain ⟨N, hMN, hJN, hHN⟩ := ((eventually_gt_atTop M).and
    ((eventually_gt_atTop J).and (hcast.eventually (eventually_gt_atTop H)))).exists
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let d (k : ℕ) : ℝ := b * (k : ℝ)^2 / N
  let t (k : ℕ) : ℝ := 1 / (1 + d k)
  let c (j k : ℕ) : ℝ := a j * (t k)^2 + e j * (1 - t k)^2
  have hd : Tendsto d atTop atTop := by
    simp only [d, sq]
    exact ((hcast.atTop_mul_atTop₀ hcast).const_mul_atTop hb).atTop_div_const hN
  have ht : Tendsto t atTop (𝓝 0) := by
    have hD : Tendsto (fun k => 1 + d k) atTop atTop :=
      tendsto_atTop_mono (f := d) (fun _ => le_add_of_nonneg_left zero_le_one) hd
    exact tendsto_const_nhds.div_atTop hD
  have hc (j : ℕ) : Tendsto (c j) atTop (𝓝 (e j)) := by
    have h₁ : Tendsto (fun k => 1 - t k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    simpa [c] using (((ht.pow 2).const_mul (a j)).add ((h₁.pow 2).const_mul (e j)))
  have hprod (k j : ℕ) : (1 + d k)^2 * c j k = a j + (d k)^2 * e j := by
    have hp : 0 < 1 + d k := by unfold d; positivity
    dsimp [c, t]
    field_simp
    ring
  let F : (n : ℕ) → ((m : ℕ) → m < n → ℕ → ℝ) → ℕ → ℝ :=
    fun n old k => if h : n < s then (n : ℝ) else
      ∑ j ∈ Finset.range s, c j k * old (n - 1 - j) (by omega) k
  let u (n : ℕ) := Nat.strongRecOn (motive := fun _ => ℕ → ℝ) n F
  have hstart (n : ℕ) (hn : n < s) (k : ℕ) : u n k = (n : ℝ) := by
    unfold u
    rw [Nat.strongRecOn_eq]
    simp [F, hn]
  have hrec (n : ℕ) (hn : s ≤ n) (k : ℕ) :
      u n k = ∑ j ∈ Finset.range s, c j k * u (n - 1 - j) k := by
    unfold u
    rw [Nat.strongRecOn_eq]
    simp [F, not_lt.mpr hn]
  have hlim (n : ℕ) : Tendsto (u n) atTop (𝓝 (n : ℝ)) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < s
      · rw [show u n = fun _ => (n : ℝ) from funext (hstart n h)]
        exact tendsto_const_nhds
      · have hsn := le_of_not_gt h
        have hu : u n = fun k => ∑ j ∈ Finset.range s, c j k * u (n - 1 - j) k :=
          funext (hrec n hsn)
        rw [hu, ← hlin n hsn]
        exact tendsto_finsetSum (f := fun j k => c j k * u (n - 1 - j) k)
          (Finset.range s) (fun j _ => (hc j).mul (ih (n - 1 - j) (by omega)))
  have hhist : Tendsto (fun k => C * ∑ j ∈ Finset.range (J + 1), |u j k|) atTop (𝓝 H) :=
    (tendsto_finsetSum (Finset.range (J + 1)) (fun j _ => (hlim j).abs)).const_mul C
  obtain ⟨k, hk, hstrict⟩ := ((eventually_gt_atTop K).and (hhist.eventually_lt (hlim N) hHN)).exists
  refine ⟨N, k, hMN, hJN, hk, fun i => u i k, fun i hi => hstart i hi k, ?_,
    hstrict.trans_le (le_abs_self _)⟩
  intro n hn
  change (1 + d k)^2 * u n k =
    ∑ j ∈ Finset.range s, (a j + (d k)^2 * e j) * u (n - 1 - j) k
  rw [hrec n hn k, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← mul_assoc, hprod]
