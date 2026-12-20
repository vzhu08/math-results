import AstraLive.Table

/-! Split on an initial segment of possible least components. An extra child
always keeps the entire remainder, with a larger common lower bound. -/

namespace Unitary

def prefixCheck (m u b : ℕ) (back : Rule) :
    ℕ → List ℕ → ℕ → List Rule → Bool
  | 0, _, l, _ => back.run m u b l
  | _+1, [], _, _ => false
  | k+1, c::cs, l, rs =>
    if (Nat.gcd m c).beq 1 && viable m u b l c then
      match rs with
      | [] => false
      | r::tail => r.run (m*c) (numer u b c) (denom u b c) (c+1) &&
        prefixCheck m u b back k cs (c+1) tail
    else prefixCheck m u b back k cs (c+1) rs

theorem prefix_sound {m u b l k : ℕ} {back : Rule} {cs : List ℕ} {rs : List Rule}
    (ht : Complete l cs) (ok : prefixCheck m u b back k cs l rs = true) : Closed m u b l := by
  induction k generalizing l cs rs with
  | zero =>
    simp only [prefixCheck] at ok
    exact back.sound ok
  | succ k ih =>
    cases cs with
    | nil => simp [prefixCheck] at ok
    | cons c cs =>
      rw [Complete] at ht
      obtain ⟨low, _, ht⟩ := ht
      rw [prefixCheck.eq_def] at ok
      dsimp only at ok
      intro xs h
      have hmin : ∀ i ∈ xs, c ≤ i :=
        fun i hi => low i (h.comp i hi) (h.odd i hi) (h.floor i hi)
      by_cases hc : c ∈ xs
      · have e := List.perm_cons_erase hc
        have h' := h.perm e
        have hv : ((Nat.gcd m c).beq 1 && viable m u b l c) = true :=
          Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (h.apart hc).gcd_eq_one, h'.viable⟩
        rw [ite_eq_left hv] at ok
        cases rs with
        | nil => contradiction
        | cons r tail =>
          rw [e.prod_eq, List.prod_cons, ← mul_assoc]
          apply r.sound (Bool.and_eq_true_iff.mp ok).1
          exact h'.take fun i hi => Nat.lt_of_le_of_ne
            (hmin i (e.mem_iff.mpr (List.mem_cons_of_mem _ hi))) (h'.other i hi).symm
      · have h' : Rest m u b (c+1) xs :=
          { h with floor := fun i hi =>
              Nat.lt_of_le_of_ne (hmin i hi) (by rintro rfl; exact hc hi) }
        split at ok
        · cases rs with
          | nil => contradiction
          | cons r tail => exact ih ht (Bool.and_eq_true_iff.mp ok).2 xs h'
        · exact ih ht ok xs h'

def minimum (w : Table) (k : ℕ) (rs : List Rule) (back : Rule) : Rule where
  run m u b l := w.start.ble (floorAt u b l) &&
    prefixCheck m u b back k w.values (floorAt u b l) rs
  sound := by
    intro m u b l ok xs h
    obtain ⟨hw, hs⟩ := Bool.and_eq_true_iff.mp ok
    apply prefix_sound (w.valid.mono (Nat.ble_eq.mp hw)) hs xs
    cases xs with
    | nil => exact { h with floor := by simp }
    | cons c cs => exact h.adjust

end Unitary
