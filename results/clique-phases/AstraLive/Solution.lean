import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic

namespace DiscreteArgmax

noncomputable def forwardSlope (F d : ℕ → ℝ) (n : ℕ) : ℝ :=
  (F (n + 1) - F n) / (d (n + 1) - d n)

def Maximizes (F : ℕ → ℝ) (a t : ℕ) : Prop :=
  a ≤ t ∧ ∀ u : ℕ, a ≤ u → F u ≤ F t

variable {F d : ℕ → ℝ} {a s b : ℕ}

private theorem step_signs {n : ℕ}
    (hd : StrictMonoOn d (Set.Ici a)) (hn : a ≤ n) :
    (0 < forwardSlope F d n ↔ F n < F (n + 1)) ∧
    (forwardSlope F d n < 0 ↔ F (n + 1) < F n) := by
  have hn' : a ≤ n + 1 := hn.trans (Nat.le_succ n)
  have hden : 0 < d (n + 1) - d n :=
    sub_pos.mpr (hd (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr hn')
      (Nat.lt_succ_self n))
  constructor
  · rw [forwardSlope, lt_div_iff₀ hden, zero_mul, sub_pos]
  · rw [forwardSlope, div_lt_iff₀ hden, zero_mul, sub_neg]

private theorem chain_steps (R : ℕ → ℕ → Prop)
    (htrans : ∀ i j k, R i j → R j k → R i k)
    {i j : ℕ} (hij : i < j)
    (hstep : ∀ n, i ≤ n → n < j → R n (n + 1)) : R i j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ j ih =>
    have hle : i ≤ j := Nat.le_of_lt_succ hij
    have hlast : R j (j + 1) := hstep j hle (Nat.lt_succ_self j)
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hfirst : R i j :=
        ih hlt (fun n hin hnj => hstep n hin (lt_trans hnj (Nat.lt_succ_self j)))
      exact htrans i j (j + 1) hfirst hlast
    · rw [heq]
      exact hlast

private theorem maxima_of_signs
    (hd : StrictMonoOn d (Set.Ici a))
    (ha : a ≤ s) (hsb : s ≤ b) (hb : b ≤ s + 1)
    (heq : F b = F s)
    (hl : ∀ n, a ≤ n → n < s → 0 < forwardSlope F d n)
    (hr : ∀ n, b ≤ n → forwardSlope F d n < 0) :
    (∀ t, Maximizes F a t ↔ t = s ∨ t = b) ∧
    (∀ t, a ≤ t → t ≠ s → t ≠ b → F t < F s) := by
  have hstrict : ∀ t, a ≤ t → t ≠ s → t ≠ b → F t < F s := by
    intro t ht hts htb
    rcases lt_or_gt_of_ne hts with hlt | hgt
    · refine chain_steps (fun i j => F i < F j)
        (fun _ _ _ h₁ h₂ => lt_trans h₁ h₂) hlt ?_
      intro n htn hns
      have hn : a ≤ n := ht.trans htn
      exact (step_signs (F := F) hd hn).1.mp (hl n hn hns)
    · have hbt : b < t :=
        lt_of_le_of_ne (hb.trans (Nat.succ_le_of_lt hgt)) (Ne.symm htb)
      rw [← heq]
      refine chain_steps (fun i j => F j < F i)
        (fun _ _ _ h₁ h₂ => lt_trans h₂ h₁) hbt ?_
      intro n hbn _
      have hn : a ≤ n := (ha.trans hsb).trans hbn
      exact (step_signs (F := F) hd hn).2.mp (hr n hbn)
  have hmax : ∀ u, a ≤ u → F u ≤ F s := by
    intro u hu
    by_cases hus : u = s
    · exact le_of_eq (congrArg F hus)
    by_cases hub : u = b
    · exact le_of_eq ((congrArg F hub).trans heq)
    exact (hstrict u hu hus hub).le
  refine ⟨?_, hstrict⟩
  intro t
  constructor
  · rintro ⟨ht, hm⟩
    by_cases hts : t = s
    · exact Or.inl hts
    right
    by_contra htb
    exact (not_lt_of_ge (hm s ha)) (hstrict t ht hts htb)
  · rintro (rfl | rfl)
    · exact ⟨ha, hmax⟩
    · refine ⟨ha.trans hsb, ?_⟩
      intro u hu
      rw [heq]
      exact hmax u hu

theorem maximizers_of_tie
    (hd : StrictMonoOn d (Set.Ici a))
    (hdec : StrictAntiOn (forwardSlope F d) (Set.Ici a))
    (ha : a ≤ s) (htie : F s = F (s + 1)) :
    (∀ t, Maximizes F a t ↔ t = s ∨ t = s + 1) ∧
    (∀ t, a ≤ t → t ≠ s → t ≠ s + 1 → F t < F s) := by
  have hzero : forwardSlope F d s = 0 := by
    rw [forwardSlope, htie, sub_self, zero_div]
  refine maxima_of_signs (F := F) (b := s + 1) hd ha
    (Nat.le_succ s) le_rfl htie.symm ?_ ?_
  · intro n hn hns
    exact lt_of_eq_of_lt hzero.symm
      (hdec (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr ha) hns)
  · intro n hn
    have hsn : s < n := hn
    have han : a ≤ n := ha.trans hsn.le
    exact lt_of_lt_of_eq
      (hdec (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr han) hsn) hzero

theorem unique_maximizer_of_neighbors
    (hd : StrictMonoOn d (Set.Ici a))
    (hdec : StrictAntiOn (forwardSlope F d) (Set.Ici a))
    (ha : a ≤ s)
    (hleft : a < s → F (s - 1) < F s)
    (hright : F (s + 1) < F s) :
    (∀ t, Maximizes F a t ↔ t = s) ∧
    (∀ t, a ≤ t → t ≠ s → F t < F s) := by
  have hl : ∀ n, a ≤ n → n < s → 0 < forwardSlope F d n := by
    intro n hn hns
    cases s with
    | zero => exact (Nat.not_lt_zero n hns).elim
    | succ k =>
      have hnk : n ≤ k := Nat.le_of_lt_succ hns
      have hak : a ≤ k := hn.trans hnk
      have hstep : F k < F (k + 1) := hleft (lt_of_le_of_lt hn hns)
      have hpos : 0 < forwardSlope F d k :=
        (step_signs (F := F) hd hak).1.mpr hstep
      exact lt_of_lt_of_le hpos
        (hdec.antitoneOn (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr hak) hnk)
  have hr : ∀ n, s ≤ n → forwardSlope F d n < 0 := by
    intro n hsn
    have han : a ≤ n := ha.trans hsn
    have hneg : forwardSlope F d s < 0 :=
      (step_signs (F := F) hd ha).2.mpr hright
    exact lt_of_le_of_lt
      (hdec.antitoneOn (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr han) hsn) hneg
  obtain ⟨hmax, hstrict⟩ :=
    maxima_of_signs (F := F) (b := s) hd ha le_rfl (Nat.le_succ s) rfl hl hr
  refine ⟨?_, fun t ht hne => hstrict t ht hne hne⟩
  intro t
  rw [hmax t, or_self]

end DiscreteArgmax