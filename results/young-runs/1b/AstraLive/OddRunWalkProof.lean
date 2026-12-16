import AstraLive.OddRunWalk
import AstraLive.OddRunTableauxProof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace YoungRuns

variable {n : ℕ}

private theorem visits_full (w : Label n → Row) (r : Row) :
    rowVisits w r (3 * n) = (rowFiber w r).card := by
  unfold rowVisits
  congr 1
  exact Finset.filter_true_of_mem fun k _ => k.isLt

private theorem visits_prefix (w : Label n → Row) (r : Row) (k : Label n) :
    rowVisits w r (k.val + 1) = prefixCount w r k := by
  simp only [rowVisits, prefixCount]
  congr
  ext j
  simp only [Fin.le_def, Nat.lt_succ_iff]

private theorem visits_step (w : Label n → Row) (r : Row) (k : Label n) :
    rowVisits w r (k.val + 1) = rowVisits w r k.val + if w k = r then 1 else 0 := by
  classical
  let s := (rowFiber w r).filter fun j => j.val < k.val
  have hnot : k ∉ s := by simp [s]
  unfold rowVisits
  split_ifs with hr
  · have h :
        (rowFiber w r).filter (fun j => j.val < k.val + 1) = insert k s := by
      ext j
      simp only [s, rowFiber, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, hle⟩
        by_cases hlt : j.val < k.val
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl (Fin.ext (by omega))
      · rintro (rfl | ⟨hj, hlt⟩)
        · exact ⟨hr, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [h, Finset.card_insert_of_notMem hnot]
  · rw [add_zero]
    congr 1
    ext j
    simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hle⟩
      refine ⟨hj, ?_⟩
      by_contra! hlt
      have hjeq : j = k := Fin.ext (by omega)
      exact hr (hjeq ▸ hj)
    · rintro ⟨hj, hlt⟩
      exact ⟨hj, by omega⟩

theorem path_start (w : Label n → Row) : pathOfWord w 0 = (0, 0) := by
  simp [pathOfWord, rowVisits]

/-- The cumulative row gaps evolve by the precise shifts of the written proof. -/
theorem path_step (w : Label n → Row) (k : Label n) :
    pathOfWord w (k.val + 1) = pathOfWord w k.val + direction (w k) := by
  have h0 := visits_step w 0 k
  have h1 := visits_step w 1 k
  have h2 := visits_step w 2 k
  unfold pathOfWord direction
  rw [h0, h1, h2]
  generalize w k = c
  fin_cases c <;> simp [Fin.ext_iff] <;> omega

/-- A straight jump is legal exactly when all its intermediate points are legal,
provided the starting point is in the quadrant. -/
theorem straight_jump_inside (r : Row) (x : LatticePoint) (len : ℕ)
    (hx : 0 ≤ x.1 ∧ 0 ≤ x.2) :
    (0 ≤ (x + len • direction r).1 ∧ 0 ≤ (x + len • direction r).2) ↔
    ∀ k ≤ len, 0 ≤ (x + k • direction r).1 ∧ 0 ≤ (x + k • direction r).2 := by
  constructor
  · intro hend k hk
    fin_cases r <;> simp [direction, Fin.ext_iff] at hend ⊢ <;> omega
  · exact fun h => h len le_rfl

private theorem row_cards_sum (w : Label n → Row) :
    (rowFiber w 0).card + (rowFiber w 1).card + (rowFiber w 2).card = 3 * n := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
    (t := Finset.univ) (g := w)
  simpa [rowFiber, Fin.sum_univ_three, add_assoc] using h

private theorem return_iff (w : Label n → Row) :
    pathOfWord w (3 * n) = (0, 0) ↔ ∀ r, (rowFiber w r).card = n := by
  constructor
  · intro h r
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [pathOfWord, visits_full] at h₁ h₂
    have hsum := row_cards_sum w
    fin_cases r <;> first
    | change (rowFiber w 0).card = n; omega
    | change (rowFiber w 1).card = n; omega
    | change (rowFiber w 2).card = n; omega
  · intro h
    simp [pathOfWord, visits_full, h]

private theorem quadrant_iff (w : Label n → Row) :
    (∀ m ≤ 3 * n, 0 ≤ (pathOfWord w m).1 ∧ 0 ≤ (pathOfWord w m).2) ↔
    (∀ k, Antitone fun r => prefixCount w r k) := by
  constructor
  · intro h k r s hrs
    have hb := h (k.val + 1) k.isLt
    simp only [pathOfWord, visits_prefix] at hb
    fin_cases r <;> fin_cases s <;> simp_all [Fin.le_def]
    omega
  · intro h m hm
    cases m with
    | zero => simp [path_start]
    | succ m =>
      let k : Label n := ⟨m, hm⟩
      change 0 ≤ (pathOfWord w (k.val + 1)).1 ∧ 0 ≤ (pathOfWord w (k.val + 1)).2
      simp only [pathOfWord, visits_prefix]
      have h01 : prefixCount w 1 k ≤ prefixCount w 0 k :=
        h k (show (0 : Row) ≤ 1 by decide)
      have h12 : prefixCount w 2 k ≤ prefixCount w 1 k :=
        h k (show (1 : Row) ≤ 2 by decide)
      exact ⟨by omega, by omega⟩

theorem H_eq_card_odd_excursion (n : ℕ) : H n = Fintype.card (OddExcursion n) := by
  rw [H_eq_card_odd_ballot_word]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun w =>
    and_congr (return_iff w).symm (and_congr (quadrant_iff w).symm Iff.rfl)

end YoungRuns
