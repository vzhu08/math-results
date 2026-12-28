import AstraLive.Modes
import AstraLive.Grid

namespace Kohn

private lemma collect_modes {K : ℕ} {f : ℕ → ℕ → ℂ} {m : Bool → ℂ → ℂ → ℂ}
    (h : Modes K f m) :
    ∃ (ι : Type) (_ : Fintype ι) (A B C D : ι → ℂ),
      (∀ i, A i ^ K = 1 ∧ B i ^ K = 1 ∧ orderOf (A i) = orderOf (B i)) ∧
      (∀ a b, f a b = ∑ i, (C i + ((a : ℂ) + (b : ℂ))*D i) * A i ^ a * B i ^ b) ∧
      (∀ q x y, m q x y = ∑ i, if A i = x ∧ B i = y⁻¹ then (if q then D i else C i)
        else 0) := by
  induction h with
  | atom A B C D ha hb he =>
    refine ⟨Unit, inferInstance, fun _ => A, fun _ => B, fun _ => C, fun _ => D,
      fun _ => ⟨ha, hb, he⟩, fun a b => ?_, fun q x y => ?_⟩ <;> simp
  | add _ _ ih ig =>
    obtain ⟨ι, iι, A, B, C, D, hp, hf, hm⟩ := ih
    obtain ⟨κ, iκ, E, F, G, H, hp', hg, hn⟩ := ig
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim A E, Sum.elim B F, Sum.elim C G,
      Sum.elim D H, ?_, fun a b => ?_, fun q x y => ?_⟩
    · rintro (i | j)
      · exact hp i
      · exact hp' j
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hf, hg]
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hm, hn]
      rfl
  | scale c _ ih =>
    obtain ⟨ι, iι, A, B, C, D, hp, hf, hm⟩ := ih
    refine ⟨ι, inferInstance, A, B, fun i => c*C i, fun i => c*D i, hp,
      fun a b => ?_, fun q x y => ?_⟩
    · simp only [hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp only [hm, Finset.mul_sum, mul_ite, mul_zero]
  | zero =>
    refine ⟨Empty, inferInstance, 0, 0, 0, 0, fun i => Empty.elim i,
      fun a b => ?_, fun q x y => ?_⟩ <;> simp

theorem expand {K : ℕ} (hk : 0 < K) {f : ℕ → ℕ → ℂ} {m : Bool → ℂ → ℂ → ℂ}
    (h : Modes K f m)
    (hinv : ∀ (ι : Type) [Fintype ι] (A B C : ι → ℂ) (R S : ι → ℕ),
      (∀ i, A i ^ K = 1 ∧ B i ^ K = 1 ∧ orderOf (A i) = orderOf (B i)) →
      (∀ a b, f a b = ∑ i, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b) →
      ∀ a b, f a b = 0)
    (q : Bool) (x y : ℂ) (hx : x^K = 1) (hy : y^K = 1) : m q x y = 0 := by
  obtain ⟨ι, iι, A, B, C, D, hp, hf, hm⟩ := collect_modes h
  have hz : ∀ a b, f a b = 0 := by
    refine hinv (ι ⊕ ι ⊕ ι) (Sum.elim A (Sum.elim A A)) (Sum.elim B (Sum.elim B B))
      (Sum.elim C (Sum.elim D D))
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) ?_ ?_
    · rintro (i | i | i) <;> exact hp i
    · intro a b
      rw [hf]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  have hg := grid hk C D A B (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun a b => (hf a b).symm.trans (hz a b)) hx
    (show (y⁻¹)^K = 1 by rw [inv_pow, hy, inv_one])
  rw [hm]
  cases q
  · simpa using hg.1
  · simpa using hg.2

end Kohn
