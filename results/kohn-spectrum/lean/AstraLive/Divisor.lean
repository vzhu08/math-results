import AstraLive.Link
import AstraLive.Separate

namespace Kohn

theorem invert {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k)
    (A B C : ι → ℂ) (R S : ι → ℕ)
    (he : ∀ i, A i ^ k = 1 ∧ B i ^ k = 1 ∧ orderOf (A i) = orderOf (B i)) :
    let f := fun a b : ℕ =>
      ∑ i, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b
    (∀ a b : ℕ, f a b = f b a) →
    (∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n / a)) = 0) →
    ∀ a b : ℕ, f a b = 0 := by
  intro f hs hd a b
  have h1 := fun i => (he i).1
  have h2 := fun i => (he i).2.1
  have sep := separate hk A B C R S h1 h2 hs hd
  let s := Finset.univ.image (fun i => (R i,S i))
  let g (p : ℕ × ℕ) (i : ι) := if R i = p.1 ∧ S i = p.2 then C i else 0
  have hz (p : ℕ × ℕ) : (∑ i, g p i * A i ^ a * B i ^ b) = 0 := by
    apply all_units A B (g p) p.1 p.2 (fun i => (he i).2.2) k 1 hk (by simp)
    · simpa using h1
    · simpa using h2
    exact fun n u v hn _ hu hv => sep p.1 p.2 n u v hn hu hv
  have H : (∑ p ∈ s, (∑ i, g p i * A i ^ a * B i ^ b) * (a : ℂ)^p.1 * (b : ℂ)^p.2) = 0 := by
    simp [hz]
  simp only [Finset.sum_mul] at H
  rw [Finset.sum_comm] at H
  refine Eq.trans ?_ H
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (R i,S i)
    (show (R i, S i) ∈ s from Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩)]
  · simp only [g, and_self, ↓reduceIte]
    ring
  intro p _ hp
  have hn : ¬(R i = p.1 ∧ S i = p.2) := fun h => hp (Prod.ext h.1.symm h.2.symm)
  simp [g,hn]

end Kohn
