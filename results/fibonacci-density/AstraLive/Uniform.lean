import AstraLive.Peel
import AstraLive.Labels

namespace FibSums.Lacunary

open Finset
noncomputable section

theorem uniform {q : ℝ} (hq : 1 < q) :
    ∃ K L : ℕ, 0 < K ∧
      ∀ u : ℕ → ℝ, Growth u q →
      (∀ (v : ℝ) (F : Finset (ℕ × ℕ)),
        (∀ r ∈ F, r.1 ≤ r.2 ∧ u r.2 + u r.1 = v) → F.card ≤ L) ∧
      (∀ (v : ℝ) (F : Finset (ℕ × ℕ)),
        (∀ r ∈ F, r.1 < r.2 ∧ u r.2 - u r.1 = v) → F.card ≤ L) ∧
      (∀ i j k l : ℕ, i+K ≤ j → k+K ≤ l →
        (u j + u i = u l + u k ∨ u j - u i = u l - u k) → i = k ∧ j = l) ∧
      ∀ (n : ℕ) (v : ℝ) (F : Finset Rep),
        (∀ r ∈ F, Signed u K v r ∧ r.1.card + r.2.card = n) → F.card ≤ L^n := by
  obtain ⟨p⟩ := choose_scale hq
  exact ⟨p.K,p.L,p.gap,fun _ h =>
    ⟨sums p h,differences p h,label p h,signed_bound p h⟩⟩

theorem four_terms {q : ℝ} (hq : 1 < q) :
    ∃ K C : ℕ, 0 < K ∧ ∀ u : ℕ → ℝ, Growth u q → ∀ v : ℝ, ∀ F : Finset Rep,
      (∀ r ∈ F, Signed u K v r ∧ r.1.card = 2 ∧ r.2.card = 2) → F.card ≤ C := by
  obtain ⟨K,L,hK,ht⟩ := uniform hq
  refine ⟨K,L^4,hK,fun u h v F hf => (ht u h).2.2.2 4 v F ?_⟩
  intro r hr
  obtain ⟨hs,ha,hb⟩ := hf r hr
  exact ⟨hs,by rw [ha,hb]⟩

end
end FibSums.Lacunary
