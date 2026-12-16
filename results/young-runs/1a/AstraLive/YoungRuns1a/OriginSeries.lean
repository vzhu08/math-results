import AstraLive.YoungRuns1a.BanachWalk
import AstraLive.YoungRuns1a.ShiftKernel
import AstraLive.YoungRuns1a.RunExcursions
import AstraLive.YoungRuns1a.Conjecture

namespace YoungRuns1a

open scoped Classical
noncomputable section

def Closed {m : ℕ} (w : Fin m → Fin 3) : Prop :=
  (∀ k, Quadrant (position w k)) ∧ position w m = 0

private theorem legal_ofFn {m : ℕ} (w : Fin m → Fin 3) :
    Legal (List.ofFn w) ↔ NoSingleton w := by
  have he (l : List (Fin 3)) (hl : l.length = m) :
      Legal l ↔ NoSingleton (listLetters l hl) := by subst m; rfl
  rw [he _ List.length_ofFn, listLetters_ofFn]

private theorem suffix_apply {m : ℕ} (w : Fin m → Fin 3) (t : ℂ) (k : ℕ) (hk : k ≤ m) :
    ((((List.ofFn w).drop k).map (weightedStep t)).prod mass).val (position w k) =
      if (∀ j ≥ k, Quadrant (position w j)) ∧ position w m = 0 then t^(m-k) else 0 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [List.drop_eq_nil_iff.mpr (by simp), List.map_nil, List.prod_nil]
    change mass.val (position w m) = _
    rw [mass, lp.single_apply, Pi.single_apply]
    by_cases h : position w m = 0
    · have hs (j : ℕ) (hj : m ≤ j) : Quadrant (position w j) := by
        have he (r : Fin 3) : prefixCount w r j = (rowSet w r).card := by
          have hlt (i : Fin m) (_ : i ∈ rowSet w r) : i.val < j := lt_of_lt_of_le i.isLt hj
          simp [prefixCount, prefixSet, Finset.filter_true_of_mem hlt]
        have heq : position w j = position w m := by simp only [position, he, prefixCount_end]
        rw [heq, h]
        exact ⟨le_rfl, le_rfl⟩
      simp [h]
      exact hs
    · simp [h]
  | of_succ k hk ih =>
    have he : position w k + step (w ⟨k, hk⟩) = position w (k+1) :=
      (position_succ w ⟨k, hk⟩).symm
    rw [List.drop_eq_getElem_cons (by simpa using hk), List.getElem_ofFn,
      List.map_cons, List.prod_cons, mul_apply_eq_comp, weightedStep_apply, he]
    rw [ih]
    have hs : (∀ j ≥ k, Quadrant (position w j)) ↔
        Quadrant (position w k) ∧ ∀ j ≥ k+1, Quadrant (position w j) := by
      constructor
      · intro h
        exact ⟨h k le_rfl, fun j hj => h j (by omega)⟩
      · rintro ⟨h, ht⟩ j hj
        rcases hj.eq_or_lt with rfl | hj
        · exact h
        · exact ht j hj
    rw [hs, show m-k = m-(k+1)+1 by omega, pow_succ']
    by_cases h : ∀ j ≥ k+1, Quadrant (position w j)
    · simp only [iff_true_intro h, h (k+1) le_rfl, and_true, true_and, mul_ite, mul_zero, ite_and]
    · simp only [h, and_false, false_and, ite_false, mul_zero, ite_self]

theorem word_origin {m : ℕ} (w : Fin m → Fin 3) (t : ℂ) :
    originEntry (wordWeight (weightedStep t) (List.ofFn w)) =
      if NoSingleton w ∧ Closed w then t^m else 0 := by
  rw [wordWeight, legal_ofFn, ite_and]
  split
  · have hs := suffix_apply w t 0 (Nat.zero_le m)
    rw [position_zero] at hs
    by_cases h : Closed w
    · rw [ite_eq_left h]
      rw [ite_eq_left ⟨fun j _ => h.1 j, h.2⟩] at hs
      simpa [originEntry_apply] using! hs
    · rw [ite_eq_right h]
      rw [ite_eq_right (fun H => h ⟨fun j => H.1 j (Nat.zero_le j), H.2⟩)] at hs
      simpa [originEntry_apply] using! hs
  · exact map_zero _

private def closedEquiv (n : ℕ) :
    Excursion n ≃ {w : Fin (3*n) → Fin 3 // NoSingleton w ∧ Closed w} where
  toFun E := ⟨E.letters, E.runs, E.stays, E.returns⟩
  invFun w := ⟨w.val, w.property.2.1, w.property.2.2, w.property.1⟩
  left_inv E := by cases E; rfl
  right_inv w := by cases w; rfl

theorem closed_length {m : ℕ} {w : Fin m → Fin 3} (h : Closed w) : 3 ∣ m := by
  have hsum := prefixCount_total w (le_refl m)
  have h₁ := congrArg Prod.fst h.2
  have h₂ := congrArg Prod.snd h.2
  change (prefixCount w 0 m : ℤ) - prefixCount w 1 m = 0 at h₁
  change (prefixCount w 1 m : ℤ) - prefixCount w 2 m = 0 at h₂
  exact ⟨prefixCount w 0 m, by omega⟩

theorem paths_origin_three (n : ℕ) (t : ℂ) :
    originEntry (paths (weightedStep t) (3*n)) = (G n : ℂ) * t^(3*n) := by
  rw [paths, map_sum, G_eq_card_excursion, Nat.card_congr (closedEquiv n),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [word_origin, ← Finset.sum_boole, Finset.sum_mul, ite_mul, one_mul, zero_mul]

theorem paths_origin (m : ℕ) (t : ℂ) :
    originEntry (paths (weightedStep t) m) = PowerSeries.coeff m tableauSeries * t^m := by
  rw [tableauSeries, PowerSeries.coeff_mk, spreadThree]
  split
  · rename_i h
    obtain ⟨n, rfl⟩ := h
    simp [paths_origin_three]
  · rename_i h
    rw [zero_mul, paths, map_sum]
    exact Finset.sum_eq_zero (fun w _ => by
      rw [word_origin, ite_eq_right (fun hw => h (closed_length hw.2))])

theorem coeff_tableau_bound (m : ℕ) :
    ‖PowerSeries.coeff m tableauSeries‖ ≤ 3 * (2 : ℝ)^m := by
  have hb := (norm_originEntry _).trans
    (norm_paths (norm_nonneg _) (norm_weightedStep (1 : ℂ)) m)
  simpa [paths_origin] using hb

theorem G_bound (n : ℕ) : (G n : ℝ) ≤ 3 * 2^(3*n) := by
  simpa [tableauSeries, spreadThree] using coeff_tableau_bound (3*n)

theorem tableau_moments {r : ℝ} (hr : 0 ≤ r) (hs : r < 1 / 2) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ)^k * ‖PowerSeries.coeff m tableauSeries‖ * r^m) := by
  have h : ‖2 * r‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((summable_pow_mul_geometric_of_norm_lt_one k h).mul_left 3)
  intro m
  calc
    _ ≤ (m : ℝ)^k * (3 * (2 : ℝ)^m) * r^m := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (coeff_tableau_bound m) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The compressed-shift inverse exists in operator norm on the full open disk. -/
theorem resolvent_sum {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    IsUnit (L t) ∧ HasSum (paths (weightedStep t)) (resolvent t) :=
  analytic_walk_inverse (norm_nonneg _) ht (norm_weightedStep t)

theorem L_unit {t : ℂ} (ht : ‖t‖ < 1 / 2) : IsUnit (L t) := (resolvent_sum ht).1

theorem coeff_resolvent {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun m : ℕ => PowerSeries.coeff m tableauSeries * t^m)
      (originEntry (resolvent t)) :=
  (originEntry.hasSum (resolvent_sum ht).2).congr_fun fun m => (paths_origin m t).symm

/-- Part I, equation (1), for the original G tableau count. -/
theorem tableau_resolvent {t : ℂ} (ht : ‖t‖ < 1 / 2) :
    HasSum (fun n : ℕ => (G n : ℂ) * t^(3*n)) (originEntry (resolvent t)) := by
  have hi : Function.Injective (fun n : ℕ => 3 * n) := by intro i j h; dsimp at h; omega
  have hz (m : ℕ) (h : m ∉ Set.range (fun n : ℕ => 3*n)) :
      originEntry (paths (weightedStep t) m) = 0 := by
    have hd : ¬ 3 ∣ m := by rintro ⟨n, rfl⟩; exact h ⟨n, rfl⟩
    simp [paths_origin, tableauSeries, spreadThree, hd]
  exact ((hi.hasSum_iff (f := fun m => originEntry (paths (weightedStep t) m)) hz).mpr
    (originEntry.hasSum (resolvent_sum ht).2)).congr_fun (fun n => (paths_origin_three n t).symm)

end
end YoungRuns1a
