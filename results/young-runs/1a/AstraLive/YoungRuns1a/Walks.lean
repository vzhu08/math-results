import AstraLive.YoungRuns1a.Tableaux

namespace YoungRuns1a

private theorem row_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  have h : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by have := r.isLt; omega
  exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

@[simp] theorem prefixCount_zero {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) :
    prefixCount w r 0 = 0 := by simp [prefixCount, prefixSet]

theorem prefixCount_end {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) :
    prefixCount w r m = (rowSet w r).card := by
  simp [prefixCount, prefixSet, Finset.filter_true_of_mem, Fin.is_lt]

theorem prefixCount_succ {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (k : Fin m) :
    prefixCount w r (k.val + 1) = prefixCount w r k.val + if w k = r then 1 else 0 := by
  classical
  unfold prefixCount
  split
  · rename_i hk
    have he : prefixSet w r (k.val + 1) = insert k (prefixSet w r k.val) := by
      ext i
      simp only [mem_prefixSet, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hi⟩
        by_cases h : i.val = k.val
        · exact Or.inl (Fin.ext h)
        · exact Or.inr ⟨hw, by omega⟩
      · rintro (rfl | ⟨hw, hi⟩)
        · exact ⟨hk, Nat.lt_succ_self _⟩
        · exact ⟨hw, by omega⟩
    rw [he, Finset.card_insert_of_notMem]
    simp
  · rename_i hk
    have he : prefixSet w r (k.val + 1) = prefixSet w r k.val := by
      ext i
      simp only [mem_prefixSet, and_congr_right_iff]
      intro hw
      have h : i.val ≠ k.val := fun h => hk ((congrArg w (Fin.ext h)).symm.trans hw)
      omega
    simp [he]

@[simp] theorem position_zero {m : ℕ} (w : Fin m → Fin 3) : position w 0 = (0, 0) := by
  simp [position]

theorem position_succ {m : ℕ} (w : Fin m → Fin 3) (k : Fin m) :
    position w (k.val + 1) = position w k.val + step (w k) := by
  unfold position
  rw [prefixCount_succ, prefixCount_succ, prefixCount_succ]
  generalize w k = r
  rcases row_cases r with rfl | rfl | rfl <;>
    apply Prod.ext <;> simp [step] <;> omega

theorem quadrant_iff_ballot {m : ℕ} (w : Fin m → Fin 3) (k : ℕ) :
    Quadrant (position w k) ↔
      ∀ r s : Fin 3, r < s → prefixCount w s k ≤ prefixCount w r k := by
  constructor
  · rintro ⟨h₁, h₂⟩ r s hrs
    change 0 ≤ (prefixCount w 0 k : ℤ) - prefixCount w 1 k at h₁
    change 0 ≤ (prefixCount w 1 k : ℤ) - prefixCount w 2 k at h₂
    rcases row_cases r with rfl | rfl | rfl <;>
      rcases row_cases s with rfl | rfl | rfl <;>
      simp at hrs <;> omega
  · intro h
    have h₁ := h 0 1 (by decide)
    have h₂ := h 1 2 (by decide)
    exact ⟨by simp only [position]; omega, by simp only [position]; omega⟩

theorem prefixCount_total {m : ℕ} (w : Fin m → Fin 3) {k : ℕ} (hk : k ≤ m) :
    prefixCount w 0 k + prefixCount w 1 k + prefixCount w 2 k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin m := ⟨k, by omega⟩
    rw [show k = i.val from rfl, prefixCount_succ, prefixCount_succ, prefixCount_succ]
    have hsum := ih (by omega)
    change prefixCount w 0 i.val + prefixCount w 1 i.val + prefixCount w 2 i.val = i.val at hsum
    generalize w i = r
    rcases row_cases r with rfl | rfl | rfl <;> simp <;> omega

theorem returns_iff_balanced {n : ℕ} (w : Fin (3 * n) → Fin 3) :
    position w (3 * n) = (0, 0) ↔ ∀ r, (rowSet w r).card = n := by
  constructor
  · intro h r
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hsum := prefixCount_total w (le_refl (3 * n))
    simp only [position, prefixCount_end] at h₁ h₂
    rw [prefixCount_end, prefixCount_end, prefixCount_end] at hsum
    rcases row_cases r with rfl | rfl | rfl <;> omega
  · intro h
    simp [position, prefixCount_end, h]

def ballotWalkEquiv (n : ℕ) : RestrictedBallotWord n ≃ Excursion n where
  toFun W :=
    ⟨W.val.word, fun k => (quadrant_iff_ballot ..).mpr (W.val.ballot k),
      (returns_iff_balanced _).mpr W.val.balanced, W.property⟩
  invFun E :=
    ⟨⟨E.letters, (returns_iff_balanced _).mp E.returns,
      fun k => (quadrant_iff_ballot ..).mp (E.stays k)⟩, E.runs⟩
  left_inv W := by rcases W with ⟨⟨_, _, _⟩, _⟩; rfl
  right_inv E := by cases E; rfl

theorem G_eq_card_excursion (n : ℕ) : G n = Nat.card (Excursion n) :=
  (G_eq_card_ballotWord n).trans (Nat.card_congr (ballotWalkEquiv n))

/-- A straight run lies in the quadrant as soon as both endpoints do. -/
theorem straight_run {p : Point} {r : Fin 3} {k t : ℕ} (ht : t ≤ k)
    (h₀ : Quadrant p) (hk : Quadrant (p + displacement r k)) :
    Quadrant (p + displacement r t) := by
  obtain ⟨h₁, h₂⟩ := h₀
  rcases row_cases r with rfl | rfl | rfl <;>
    simp [Quadrant, displacement, step] at hk ⊢ <;> omega

end YoungRuns1a
