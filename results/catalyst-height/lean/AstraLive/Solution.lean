import AstraLive.Frame

theorem CatalystHeight.frame_lower
    (A B H : ℝ) (hA : 0 < A) (hH : 0 ≤ H) (hB : H < B)
    (p q r s : Fin 3 → ℝ)
    (hp : ∀ i, 1 ≤ p i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ p i)
    (hr : ∀ i, 0 < r i)
    (hdet : ∀ i, |p i * s i - q i * r i| = 1)
    (hshape : ∀ i, p i + q i ≤ (p i)^2 ∨
      (p i = 1 ∧ q i = 1 ∧ s i = r i + 1))
    (hcorner : ∀ a b c : Bool,
      |B * (if a then q 0 else p 0) * (if b then q 1 else p 1) * (if c then q 2 else p 2)
       - A * (if a then s 0 else r 0) * (if b then s 1 else r 1) * (if c then s 2 else r 2)| ≤ H) :
    A * (B - H)^2 ≤ 2 * H^3 := by
  exact CatalystHeight.lower_aux A B H hA hH hB p q r s hp hq hr hdet hshape hcorner
