import AstraLive.Scale

namespace FibSums.Lacunary

open Finset
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

theorem low (p : Scale q) (h : Growth u q) {i j : ℕ} (hij : i < j) :
    p.c*u j ≤ u j - u i := by
  have h₁ := single p h hij
  have h₂ := mul_pos p.small (h j).1
  have h₃ := congrArg (· * u j) p.margin
  have hq : 0 < q := by linarith [p.growth]
  apply le_of_mul_le_mul_left _ hq
  nlinarith

theorem sums (p : Scale q) (h : Growth u q) (v : ℝ) (F : Finset (ℕ × ℕ))
    (hf : ∀ r ∈ F, r.1 ≤ r.2 ∧ u r.2 + u r.1 = v) : F.card ≤ p.L := by
  have hi : Set.InjOn (fun r : ℕ × ℕ => r.2) ↑F := by
    intro a ha b hb e
    change a.2 = b.2 at e
    have h₁ := (hf a ha).2
    have h₂ := (hf b hb).2
    exact Prod.ext ((monotone p h).injective (by rw [e] at h₁; linarith)) e
  rw [← card_image_iff.mpr hi]
  apply window p h v
  intro j hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  obtain ⟨h₁,h₂⟩ := hf r hr
  have h₃ := (monotone p h).monotone h₁
  have h₄ : 0 < 1-p.c := by nlinarith [p.margin,p.growth,p.small]
  have h₅ := mul_pos h₄ (h r.2).1
  constructor <;> linarith [(h r.1).1]

theorem differences (p : Scale q) (h : Growth u q) (v : ℝ) (F : Finset (ℕ × ℕ))
    (hf : ∀ r ∈ F, r.1 < r.2 ∧ u r.2 - u r.1 = v) : F.card ≤ p.L := by
  have hi : Set.InjOn (fun r : ℕ × ℕ => r.2) ↑F := by
    intro a ha b hb e
    change a.2 = b.2 at e
    have h₁ := (hf a ha).2
    have h₂ := (hf b hb).2
    exact Prod.ext ((monotone p h).injective (by rw [e] at h₁; linarith)) e
  rw [← card_image_iff.mpr hi]
  apply window p h v
  intro j hj
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
  obtain ⟨h₁,h₂⟩ := hf r hr
  exact ⟨(low p h h₁).trans_eq h₂,by linarith [(h r.1).1,(h r.2).1]⟩

private theorem ordered (p : Scale q) (h : Growth u q) {i j k l : ℕ}
    (a : i+p.K ≤ j) (b : k+p.K ≤ l) (e : j < l) :
    u j + u i < u l + u k ∧ u j - u i < u l - u k := by
  have hl := single p h e
  have h₁ := separate p h a
  have h₂ := separate p h b
  have pos : 0 < 1 - p.d := by nlinarith [p.growth,p.minus]
  have h₃ := mul_le_mul_of_nonneg_left hl pos.le
  have h₄ := mul_lt_mul_of_pos_right p.minus (h j).1
  have h₅ := mul_lt_mul_of_pos_right p.plus (h j).1
  rw [mul_assoc] at h₄
  constructor <;> linarith [(h i).1,(h k).1]

theorem label (p : Scale q) (h : Growth u q) (i j k l : ℕ)
    (a : i+p.K ≤ j) (b : k+p.K ≤ l)
    (e : u j + u i = u l + u k ∨ u j - u i = u l - u k) : i = k ∧ j = l := by
  rcases lt_trichotomy j l with hl|rfl|hl
  · obtain ⟨x,y⟩ := ordered p h a b hl
    rcases e with e|e <;> linarith
  · exact ⟨(monotone p h).injective (by rcases e with e|e <;> linarith),rfl⟩
  obtain ⟨x,y⟩ := ordered p h b a hl
  rcases e with e|e <;> linarith

end
end FibSums.Lacunary
