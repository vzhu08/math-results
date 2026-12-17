import AstraLive.Greedy

open Finset

namespace BlockWeight

variable {φ : ℕ → ℝ}

lemma positive_rate (w : Weight φ) (ht : ¬ Thin φ) :
    ∃ c : ℝ, 0 < c ∧ (∀ n : ℕ, n * c ≤ φ n) ∧
      ∀ r : ℝ, r < 1 → ∃ n : ℕ, 0 < n ∧ r * φ n < n * c := by
  unfold Thin at ht
  push Not at ht
  obtain ⟨b, hb, hbl⟩ := ht
  let A := {x : ℝ | ∀ n : ℕ, n * x ≤ φ n}
  have ne : A.Nonempty := ⟨b, hbl⟩
  have bb : BddAbove A := by
    refine ⟨1, ?_⟩
    intro x hx
    simpa [w.one] using (show (1 : ℕ) * x ≤ φ 1 from hx 1)
  let c := sSup A
  have hc : 0 < c := hb.trans_le (le_csSup bb (show b ∈ A from hbl))
  refine ⟨c, hc, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn, w.zero]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [mul_comm, ← le_div_iff₀ hn']
    apply csSup_le ne
    intro x hx
    rw [le_div_iff₀ hn', mul_comm]
    exact hx n
  intro r hr
  by_cases hr0 : 0 < r
  · by_contra! he
    have hx : c / r ∈ A := by
      intro n
      rcases Nat.eq_zero_or_pos n with hn|hn
      · simp [hn, w.zero]
      rw [← mul_div_assoc, div_le_iff₀ hr0, mul_comm (φ n)]
      exact he n hn
    have : c / r ≤ c := le_csSup bb hx
    exact (not_lt_of_ge ((div_le_iff₀ hr0).mp this)) (mul_lt_of_lt_one_right hc hr)
  · refine ⟨1, Nat.one_pos, ?_⟩
    simpa [w.one] using ((le_of_not_gt hr0).trans_lt hc : r < c)

theorem all_weights (w : Weight φ) (hu : Unbounded φ) :
    ∃ d, Antitone d ∧ Saturates φ d := by
  by_cases ht : Thin φ
  · exact ⟨_, greedy w hu ht⟩
  obtain ⟨c, hc, hb, hg⟩ := positive_rate w ht
  refine ⟨fun _ => c, fun _ _ _ => le_rfl, fun _ => hc, ?_, ?_⟩
  · intro s
    simpa only [sum_const, nsmul_eq_mul] using hb s.card
  intro m r hr
  obtain ⟨n, hn, hl⟩ := hg r hr
  refine ⟨Ico m (m+n), fun i hi => (mem_Ico.mp hi).1,
    ⟨m, mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩⟩, ?_⟩
  simpa [Nat.card_Ico, nsmul_eq_mul] using hl

end BlockWeight
