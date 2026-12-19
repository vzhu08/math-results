import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- E 0 is a placeholder when finite0 is false. The value g 0 is unrestricted.
theorem ProximalGradient.variableStepScalarBounds
    (n : ℕ) (hn : 0 < n) (μ L : ℝ) (hμ : 0 ≤ μ) (hL : μ < L)
    (t u a B S r E g : ℕ → ℝ) (finite0 : Prop)
    (ht : ∀ i, i < n → 0 < t (i+1) ∧ t (i+1) ≤ 1 / L)
    (hu : ∀ i, i < n → u (i+1) = t (i+1) / (1 - μ * t (i+1)))
    (ha : ∀ i, i < n → a (i+1) = 1 + μ * u (i+1))
    (hB0 : B 0 = 1) (hS0 : S 0 = 0)
    (hB : ∀ i, i < n → B (i+1) = a (i+1) * B i)
    (hS : ∀ i, i < n → S (i+1) = S i + u (i+1) * B i)
    (hr : ∀ i, i ≤ n → 0 ≤ r i)
    (hE : ∀ i, i ≤ n → (0 < i ∨ finite0) → 0 ≤ E i)
    (hg : ∀ i, 0 < i → i ≤ n → 0 ≤ g i)
    (hradius : ∀ i, i < n → 2 * u (i+1) * E (i+1) + a (i+1) * r (i+1)^2 +
      u (i+1)^2 * g (i+1)^2 ≤ r i ^ 2)
    (hdrop : ∀ i, i < n → (0 < i ∨ finite0) →
      u (i+1) * (1 + a (i+1)) * g (i+1)^2 ≤ 2 * (E i - E (i+1)))
    (hcontract : ∀ i, i < n → 0 < i → a (i+1) * g (i+1) ≤ g i)
    (hterminal : 2 * E n ≤ 2 * g n * r n - μ * r n ^ 2) :
    2 * S n * E n + B n * r n ^ 2 + S n ^ 2 * g n ^ 2 ≤ r 0 ^ 2 ∧
    (finite0 → S n * (1 + B n) * g n ^ 2 ≤ 2 * (E 0 - E n)) ∧
    E n ≤ r 0 ^ 2 / (2 * S n * (1 + B n)) ∧
    g n ≤ r 0 / S n ∧
    (finite0 → g n ^ 2 ≤ 2 * E 0 / (S n * (1 + B n))) := by
  have transfer {x y z w : ℝ} (h : z ≤ w) (e : x - y = z - w) : x ≤ y := by
    linarith only [h, e]
  have posB (i : ℕ) (hb : B i = 1 + μ * S i) (hs : 0 ≤ S i) : 0 < B i := by
    rw [hb]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hμ hs)
  have bounds : ∀ i, i ≤ n → B i = 1 + μ * S i ∧ 0 ≤ S i ∧ (0 < i → 0 < S i) ∧
      2 * S i * E i + B i * r i ^ 2 + S i ^ 2 * g i ^ 2 ≤ r 0 ^ 2 ∧
      (finite0 → S i * (1 + B i) * g i ^ 2 ≤ 2 * (E 0 - E i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [hB0, hS0, pow_two]
    | succ i ih =>
      intro hi
      obtain ⟨hb, hs, _, hj, hd⟩ := ih (Nat.le_of_succ_le hi)
      have bp := posB i hb hs
      have up : 0 < u (i+1) := by
        obtain ⟨hp, hl⟩ := ht i hi
        have hle := (le_div_iff₀ (lt_of_le_of_lt hμ hL)).mp hl
        rw [hu i hi]
        apply div_pos hp
        apply sub_pos.mpr
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hL hp) (by rw [mul_comm]; exact hle)
      have ap : 0 ≤ a (i+1) := by
        rw [ha i hi]
        exact add_nonneg zero_le_one (mul_nonneg hμ up.le)
      have sp : 0 < S (i+1) := by
        rw [hS i hi]
        exact add_pos_of_nonneg_of_pos hs (mul_pos up bp)
      have step : S i * (u (i+1) * (1 + a (i+1)) * g (i+1)^2) ≤
          S i * (2 * (E i - E (i+1))) ∧
          S i * (a (i+1) * g (i+1))^2 ≤ S i * g i ^ 2 := by
        by_cases hz : i = 0
        · simp [hz, hS0]
        · have hp := Nat.pos_of_ne_zero hz
          exact ⟨mul_le_mul_of_nonneg_left (hdrop i hi (Or.inl hp)) hs,
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (mul_nonneg ap (hg (i+1) (Nat.succ_pos i) hi)) (hcontract i hi hp) 2) hs⟩
      refine ⟨?_, sp.le, fun _ => sp, ?_, ?_⟩
      · rw [hB i hi, hS i hi, ha i hi, hb]
        ring
      · refine le_trans ?_ hj
        apply transfer (add_le_add (add_le_add step.1
          (mul_le_mul_of_nonneg_left (hradius i hi) bp.le))
          (mul_le_mul_of_nonneg_left step.2 hs))
        rw [hS i hi, hB i hi, ha i hi, hb]
        ring
      · intro hf
        apply transfer (add_le_add (add_le_add (hd hf) (hdrop i hi (Or.inr hf)))
          (mul_le_mul_of_nonneg_left step.2 (add_nonneg zero_le_one bp.le)))
        rw [hS i hi, hB i hi, ha i hi, hb]
        ring
  obtain ⟨hb, hs, hp, hj, hd⟩ := bounds n le_rfl
  have bp := posB n hb hs
  have sp := hp hn
  have bp' := add_pos zero_lt_one bp
  have en := hE n le_rfl (Or.inl hn)
  refine ⟨hj, hd, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ (mul_pos (mul_pos zero_lt_two sp) bp')).mpr
    apply transfer (add_le_add (add_le_add hj
      (mul_le_mul_of_nonneg_left hterminal (mul_nonneg hs bp.le)))
      (sq_nonneg (S n * g n - B n * r n)))
    rw [hb]
    ring
  · apply (le_div_iff₀ sp).mpr
    apply (sq_le_sq₀ (mul_nonneg (hg n hn le_rfl) hs) (hr 0 (Nat.zero_le n))).mp
    apply transfer (add_le_add hj (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) en)
      (mul_nonneg bp.le (sq_nonneg (r n)))))
    ring
  · intro hf
    apply (le_div_iff₀ (mul_pos sp bp')).mpr
    apply transfer (add_le_add (hd hf) (mul_nonneg zero_le_two en))
    ring
