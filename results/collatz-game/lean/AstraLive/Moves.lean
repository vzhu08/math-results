import AstraLive.Game

namespace GamePeak

open Verdict
variable {x root cap d : ℕ} {b : Bool}

theorem Tree.verdict (t : Tree root cap d b x) : Verdict b x := by
  induction t with
  | known _ p => exact p
  | one => exact .one
  | winU h _ _ ih => exact .winU h ih
  | winV h _ _ ih => exact .winV h ih
  | loss h _ _ _ ih jh => exact .loss h ih jh

theorem disjoint (p : Verdict b x) : ¬ Verdict (!b) x := by
  induction p with
  | one => intro h; cases h <;> omega
  | winU h _ ih => intro q; cases q <;> first | omega | exact ih (by assumption)
  | winV h _ ih => intro q; cases q <;> first | omega | exact ih (by assumption)
  | loss h _ _ ih jh =>
    intro q; cases q <;> first | exact ih (by assumption) | exact jh (by assumption)

theorem loss_children (h : 1 < x) (p : Verdict false x) :
    Verdict true (U x) ∧ Verdict true (V x) := by
  cases p with
  | one => omega
  | loss _ i j => exact ⟨i,j⟩

theorem winning (h : Verdict true x) : Verdict false (U x) ∨ Verdict false (V x) := by
  cases h with
  | winU _ p => exact .inl p
  | winV _ p => exact .inr p

theorem twice (n : ℕ) : strip (2*n) = strip n := by
  by_cases h : n = 0
  · rw [h, Nat.mul_zero]
  rw [strip, ite_eq_left (by omega), show 2*n/2 = n by omega]

theorem jump (t : ℕ) : U (1+8*t) = 1+12*t ∧ V (1+8*t) = 1+6*t := by
  unfold U V
  rw [show 3*(1+8*t)-1 = 2*(1+12*t) by omega,
      show 3*(1+8*t)+1 = 2*(2*(1+6*t)) by omega, twice, twice, twice]
  constructor <;> rw [strip, ite_eq_right (by omega)]

/-- The implication needed from Wang's two-move equality. -/
theorem common (t : ℕ) (ht : 0 < t) (h : Verdict false (1+32*t)) :
    Verdict false (1+36*t) := by
  have ⟨a,b⟩ := loss_children (by omega) h
  rw [show 1+32*t = 1+8*(4*t) by omega, (jump _).1] at a
  rw [show 1+32*t = 1+8*(4*t) by omega, (jump _).2] at b
  have l := winning a
  have r := winning b
  rw [show 1+12*(4*t) = 1+8*(6*t) by omega, (jump _).1, (jump _).2] at l
  rw [show 1+6*(4*t) = 1+8*(3*t) by omega, (jump _).1, (jump _).2] at r
  rcases l with lp | lp
  · rcases r with rp | rp
    · rwa [show 1+12*(3*t) = 1+36*t by omega] at rp
    · apply Verdict.loss (by omega)
      · have aux : V (1+12*(6*t)) = U (1+36*t) := by
          unfold V U
          rw [show 3*(1+12*(6*t))+1 = 2*(3*(1+36*t)-1) by omega, twice]
        rw [← aux]
        exact (loss_children (by omega) lp).2
      · have aux : V (1+36*t) = U (1+6*(3*t)) := by
          unfold V U
          rw [show 3*(1+36*t)+1 = 2*(3*(1+6*(3*t))-1) by omega, twice]
        rw [aux]
        exact (loss_children (by omega) rp).1
  · rwa [show 1+6*(6*t) = 1+36*t by omega] at lp

/-- Above the cut we must expand. A winning V child forces the U subtree. -/
theorem Tree.next (t : Tree root cap d b x) (h : 1 < x) (a : root ≤ x) :
    x ≤ cap ∧ ∃ j, d = j+1 ∧
    ((∃ l, Tree root cap j l (U x)) ∨
      (¬ Verdict true (V x)) ∧ ∃ l, Tree root cap j l (V x)) := by
  cases t with
  | known hl _ => omega
  | one => omega
  | winU _ c p => exact ⟨c,_,rfl,.inl ⟨_,p⟩⟩
  | winV _ c p => exact ⟨c,_,rfl,.inr ⟨disjoint p.verdict,_,p⟩⟩
  | loss _ c p _ => exact ⟨c,_,rfl,.inl ⟨_,p⟩⟩

end GamePeak
