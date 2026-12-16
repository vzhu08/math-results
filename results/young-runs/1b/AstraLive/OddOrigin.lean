import AstraLive.OddQuadrantShift
import AstraLive.OddGradedWalk
import AstraLive.OddRunWalkProof
import AstraLive.OddRunEuler

/-! Adapt the suffix argument for G to the literal H excursion.
The residue of the difference of the gaps detects lengths mod 3. -/

namespace YoungRuns
open scoped Classical
noncomputable section

variable {m n : ℕ}

def walkPos (w : Fin m → Row) : ℕ → LatticePoint
  | 0 => 0
  | k+1 => if h : k < m then walkPos w k + direction (w ⟨k,h⟩) else walkPos w k

def oddClosed (w : Fin m → Row) : Prop :=
  walkPos w m = 0 ∧ (∀ k ≤ m, Quadrant (walkPos w k)) ∧ OddLegal (List.ofFn w)

theorem walkPos_tableau (w : Label n → Row) (k : ℕ) (hk : k ≤ 3*n) :
    walkPos w k = pathOfWord w k := by
  induction k with
  | zero => rw [walkPos, path_start]; rfl
  | succ k ih =>
    rw [walkPos, dite_eq_left (show k < 3*n by omega), ih (by omega)]
    exact (path_step w ⟨k, hk⟩).symm

theorem oddClosed_length {w : Fin m → Row} (h : oddClosed w) : 3 ∣ m := by
  have hc (k : ℕ) (hk : k ≤ m) :
      ((k : ℤ) - (walkPos w k).1 + (walkPos w k).2) % 3 = 0 := by
    induction k with
    | zero => simp [walkPos]
    | succ k ih =>
      specialize ih (by omega)
      rw [walkPos, dite_eq_left (show k < m by omega)]
      generalize w ⟨k,hk⟩ = i
      fin_cases i <;> simp [direction, Fin.ext_iff] <;> omega
  have he := hc m le_rfl
  rw [h.1] at he
  simp at he
  omega

private theorem suffix_apply (w : Fin m → Row) (t : ℂ) (k : ℕ) (hk : k ≤ m) :
    ((((List.ofFn w).drop k).map (weightedStep t)).prod mass).val (walkPos w k) =
      if walkPos w m = 0 ∧ (∀ j ≥ k, j ≤ m → Quadrant (walkPos w j)) then t^(m-k) else 0 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [List.drop_eq_nil_iff.mpr (by simp), List.map_nil, List.prod_nil]
    change mass.val (walkPos w m) = _
    rw [mass, lp.single_apply, Pi.single_apply]
    by_cases h : walkPos w m = 0
    · have hs (j : ℕ) (hj : m ≤ j) (hjm : j ≤ m) : Quadrant (walkPos w j) := by
        rw [le_antisymm hjm hj, h]
        exact ⟨le_rfl, le_rfl⟩
      rw [ite_eq_left h, ite_eq_left ⟨h, hs⟩]
      simp
    · simp [h]
  | of_succ k hk ih =>
    have he : walkPos w k + direction (w ⟨k, hk⟩) = walkPos w (k+1) := by
      rw [walkPos, dite_eq_left hk]
    rw [List.drop_eq_getElem_cons (by simpa using hk), List.getElem_ofFn,
      List.map_cons, List.prod_cons, mul_apply_eq_comp, weightedStep_apply, he, ih]
    have hs : (walkPos w m = 0 ∧ ∀ j ≥ k, j ≤ m → Quadrant (walkPos w j)) ↔
        (Quadrant (walkPos w k) ∧ Quadrant (walkPos w (k+1))) ∧
        (walkPos w m = 0 ∧ ∀ j ≥ k+1, j ≤ m → Quadrant (walkPos w j)) := by
      constructor
      · rintro ⟨h, ht⟩
        exact ⟨⟨ht k le_rfl hk.le, ht (k+1) (by omega) hk⟩, h, fun j hj => ht j (by omega)⟩
      · rintro ⟨⟨h, _⟩, he, ht⟩
        refine ⟨he, fun j hj hjm => ?_⟩
        rcases hj.eq_or_lt with rfl | hj
        · exact h
        · exact ht j hj hjm
    rw [show m-k = m-(k+1)+1 by omega, pow_succ']
    simp only [hs, ite_and, mul_ite, mul_zero]

theorem odd_word_origin (w : Fin m → Row) (t : ℂ) :
    originEntry (oddWeight (weightedStep t) (List.ofFn w)) =
      if oddClosed w then t^m else 0 := by
  have hs := suffix_apply w t 0 (Nat.zero_le m)
  rw [show walkPos w 0 = 0 from rfl] at hs
  unfold oddWeight oddClosed
  by_cases h : OddLegal (List.ofFn w)
  · rw [ite_eq_left h, originEntry_apply]
    simpa [h] using! hs
  · simp [h]

theorem oddPaths_origin_three (n : ℕ) (t : ℂ) :
    originEntry (oddPaths (weightedStep t) (3*n)) = (H n : ℂ) * t^(3*n) := by
  have he (w : Label n → Row) :
      oddClosed w ↔ pathOfWord w (3*n) = (0,0) ∧
        (∀ k ≤ 3*n, 0 ≤ (pathOfWord w k).1 ∧ 0 ≤ (pathOfWord w k).2) ∧ OddRuns w := by
    rw [oddClosed, walkPos_tableau w _ le_rfl, oddLegal_iff_oddRuns]
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    exact forall_congr' fun k => forall_congr' fun hk => by rw [walkPos_tableau w k hk]; rfl
  rw [oddPaths, map_sum, H_eq_card_odd_excursion]
  unfold OddExcursion
  rw [Fintype.card_subtype]
  simp only [odd_word_origin, he, ← Finset.sum_boole, Finset.sum_mul, ite_mul, one_mul, zero_mul]

def seriesH := stretch 3 (fun n => (H n : ℂ))

theorem oddPaths_origin (m : ℕ) (t : ℂ) :
    originEntry (oddPaths (weightedStep t) m) = PowerSeries.coeff m seriesH * t^m := by
  rw [seriesH, stretch, PowerSeries.coeff_mk]
  split
  · rename_i h
    obtain ⟨n, rfl⟩ := h
    simp [oddPaths_origin_three]
  · rename_i h
    rw [zero_mul, oddPaths, map_sum]
    exact Finset.sum_eq_zero fun w _ => by
      rw [odd_word_origin, ite_eq_right (fun hw => h (oddClosed_length hw))]

end
end YoungRuns
