import AstraLive.Leading

namespace LogObstruction

variable {𝕜 V : Type} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

private lemma zero_above (f : ℕ → ℕ → 𝕜) (n m : ℕ)
    (h : ∀ j, m ≤ j → f n j = 0) (r : ℕ) :
    ∀ j, m ≤ j → (theta^[r] f) n j = 0 := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro j hj
    rw [Function.iterate_succ_apply', theta, ih j hj, ih (j+1) (by omega)]
    simp

private lemma top_iterate (f : ℕ → ℕ → 𝕜) (n m : ℕ)
    (h : ∀ j, m < j → f n j = 0) (r : ℕ) :
    (theta^[r] f) n m = (n : 𝕜)^r * f n m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', theta, ih, zero_above f n (m+1) h r _ le_rfl]
    rw [mul_zero, add_zero, pow_succ']
    exact (mul_assoc _ _ _).symm

private lemma indicial (f : ℕ → ℕ → 𝕜) (n m : ℕ)
    (h : ∀ j, m < j → f n j = 0)
    (hold : ∀ i, i < n → ∀ j, m ≤ j → f i j = 0)
    (hval : f n m ≠ 0) (P : ℕ → Polynomial 𝕜) (eq : Annihilates P f) :
    (P 0).IsRoot (n : 𝕜) := by
  have ec := eq n m
  rw [Finset.sum_eq_single 0] at ec
  · simp only [Nat.sub_zero, top_iterate f n m h, ← mul_assoc, ← Finset.sum_mul] at ec
    have eh := (mul_eq_zero.mp ec).resolve_right hval
    rw [Polynomial.IsRoot, Polynomial.eval_eq_sum]
    exact eh
  · intro i hi hne
    refine Finset.sum_eq_zero ?_
    intro k _
    rw [zero_above f (n-i) m (hold _ (by have := Finset.mem_range.mp hi; omega)) k m le_rfl,
      mul_zero]
  · intro h0
    exact (h0 (Finset.mem_range.mpr (by omega))).elim

theorem no_euler_equation [CharZero 𝕜] (X : Expansion 𝕜 V) :
    ¬ ∃ P : ℕ → Polynomial 𝕜, P 0 ≠ 0 ∧ Annihilates P (scalar X) := by
  rintro ⟨P, hP, eq⟩
  obtain ⟨zero, lead⟩ := exact_log_degrees X
  let seq : ℕ → 𝕜 := fun m => ((X.d * (m+1) : ℕ) : 𝕜)
  have inj : Function.Injective seq := by
    intro m n h
    have h' := Nat.eq_of_mul_eq_mul_left X.hd (Nat.cast_injective h)
    exact Nat.succ.inj h'
  apply Set.infinite_range_of_injective inj
  apply (Polynomial.finite_setOfPred_isRoot hP).subset
  rintro _ ⟨m, rfl⟩
  apply indicial (scalar X) _ (m+1) _ _ (lead _ (by omega)) P eq
  · intro j hj
    exact zero _ _ (Nat.mul_lt_mul_of_pos_left hj X.hd)
  · intro i hi j hj
    exact zero _ _ (lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hj))

end LogObstruction
