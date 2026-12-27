import AstraLive.Telescope

open Finset

theorem FoldedWire.transport
    {E W : Type*} [Fintype E] [Fintype W]
    (s : ℕ) (z : Fin (s+1) → ℝ) (hz : Monotone z)
    (a b : E → Fin (s+1)) (p q : W → Fin (s+1))
    (ab : ∀ e, a e ≤ b e) (pq : ∀ w, p w ≤ q w)
    (A : E → ℝ) (B : W → ℝ) (loss : ℝ)
    (cuts : ∀ i : Fin s,
        (∑ e, if (a e).val ≤ i.val ∧ i.val < (b e).val then A e else 0) ≤
          loss + ∑ w, if (p w).val ≤ i.val ∧ i.val < (q w).val then B w else 0) :
    (∑ e, (z (b e) - z (a e)) * A e) ≤
      (z (Fin.last s) - z 0) * loss + ∑ w, (z (q w) - z (p w)) * B w := by
  exact FoldedWire.telescope s z hz a b p q ab pq A B loss cuts
