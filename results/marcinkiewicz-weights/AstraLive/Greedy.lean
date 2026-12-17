import AstraLive.Order

open Finset

namespace BlockWeight
variable {φ : ℕ → ℝ}

lemma Weight.nonneg (w : Weight φ) (n : ℕ) : 0 ≤ φ n := by
  simpa [w.zero] using w.mono (Nat.zero_le n)

lemma Weight.ge_one (w : Weight φ) {n : ℕ} (hn : 0 < n) : 1 ≤ φ n := by
  simpa [w.one] using w.mono (show 1 ≤ n from hn)

lemma step_sum (φ : ℕ → ℝ) (n : ℕ) :
    (step φ n).1 = ∑ i ∈ range n, coeff φ i := by
  induction n with
  | zero => simp [step]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

lemma step_anti (φ : ℕ → ℝ) : Antitone (fun n => (step φ n).2) := by
  apply antitone_nat_of_succ_le
  intro n
  exact min_le_left _ _

lemma step_ok (w : Weight φ) (n : ℕ) :
    0 < (step φ n).2 ∧ (step φ n).1 ≤ φ n ∧ (step φ n).1 < φ (n+1) := by
  induction n with
  | zero => simp [step, w.zero, w.one]
  | succ n ih =>
    have h : 0 < (φ (n+1) - (step φ n).1) / 2 := by linarith [ih.2.2]
    have hd : (step φ (n+1)).2 ≤ (φ (n+1) - (step φ n).1) / 2 :=
      min_le_right _ _
    have he : (step φ (n+1)).1 = (step φ n).1 + (step φ (n+1)).2 := rfl
    refine ⟨lt_min ih.1 h, ?_, ?_⟩
    · linarith
    · linarith [w.mono (Nat.le_succ (n+1))]

lemma drops (w : Weight φ) (ht : Thin φ) (m : ℕ) :
    ∃ n ≥ m, (step φ (n+1)).2 < (step φ n).2 := by
  by_contra! h
  have low (i : ℕ) : (step φ m).2 ≤ (step φ i).2 := by
    rcases le_total i m with hi | hi
    · exact step_anti φ hi
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (h i hi)
  obtain ⟨n, hn⟩ := ht _ (step_ok w m).1
  have hsum : ∑ _i ∈ range n, (step φ m).2 ≤ ∑ i ∈ range n, coeff φ i :=
    sum_le_sum (fun i _ => low (i+1))
  rw [← step_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  exact (not_lt_of_ge (hsum.trans (step_ok w n).2.1)) hn

lemma near_top (φ : ℕ → ℝ) {n : ℕ} (hd : (step φ (n+1)).2 < (step φ n).2) :
    φ (n+1) - 1 ≤ (step φ (n+1)).1 := by
  have h : (φ (n+1) - (step φ n).1) / 2 < (step φ n).2 := by
    by_contra! h'
    have eq : (step φ (n+1)).2 = (step φ n).2 := min_eq_left h'
    exact hd.ne eq
  have he : (step φ (n+1)).2 = (φ (n+1) - (step φ n).1) / 2 := min_eq_right h.le
  have ha : (step φ (n+1)).1 = (step φ n).1 + (step φ (n+1)).2 := rfl
  have hb : (step φ (n+1)).2 ≤ 1 := step_anti φ (Nat.zero_le _)
  linarith

theorem greedy (w : Weight φ) (hu : Unbounded φ) (ht : Thin φ) :
    Antitone (coeff φ) ∧ Saturates φ (coeff φ) := by
  have ha : Antitone (coeff φ) := fun _ _ hij => step_anti φ (Nat.succ_le_succ hij)
  refine ⟨ha, fun i => (step_ok w (i+1)).1, ?_, ?_⟩
  · intro s
    apply (largest_prefix ha s).trans
    rw [← step_sum]
    exact (step_ok w _).2.1
  intro m r hr
  let t := max r 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt hr zero_lt_one
  obtain ⟨k, hk⟩ := hu (((step φ m).1 + 1) / (1 - t))
  obtain ⟨n, hn, hdrop⟩ := drops w ht (max m k)
  have hm : m < n+1 := Nat.lt_succ_of_le (le_trans (le_max_left _ _) hn)
  have hnk := w.mono (le_trans (le_max_right m k) (le_trans hn (Nat.le_succ n)))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr ht1)).mp (lt_of_lt_of_le hk hnk)
  refine ⟨Ico m (n+1), fun i hi => (mem_Ico.mp hi).1, ⟨m, mem_Ico.mpr ⟨le_rfl,hm⟩⟩, ?_⟩
  rw [sum_Ico_eq_sub _ hm.le, ← step_sum, ← step_sum, Nat.card_Ico]
  apply lt_of_le_of_lt (mul_le_mul (show r ≤ t from le_max_left _ _)
    (w.mono (Nat.sub_le (n+1) m)) (w.nonneg _) ht0)
  linarith [near_top φ hdrop]

end BlockWeight
