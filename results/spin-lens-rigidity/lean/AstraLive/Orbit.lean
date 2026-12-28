import AstraLive.LensBase
import Mathlib.Tactic.IntervalCases

namespace SpectralGeometry.Spin
variable {n a : ℤ}

private lemma powers_distinct (hn : 8 < n) (hne : n ≠ 15) (ht : IsCoprime 2 n)
    (ha : IsCoprime a n) :
    Set.InjOn (fun j : ℤ => (j*a)%n) (↑({1,2,4,8,16} : Finset ℤ)) := by
  have ho : ¬ 2 ∣ n := by
    intro h
    have hh := ht.dvd_of_dvd_mul_left (z := 1) (by simpa)
    omega
  intro x hx y hy he
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hh := Int.modEq_iff_dvd.mp (show x*a ≡ y*a [ZMOD n] from he)
  rw [← sub_mul] at hh
  have hdiv := ha.symm.dvd_of_dvd_mul_right hh
  by_cases h : n ≤ 15
  · interval_cases n <;> omega
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have := Int.le_of_dvd (sub_pos.mpr hxy) hdiv
    omega
  · exact hxy
  rw [← Int.dvd_neg,neg_sub] at hdiv
  have := Int.le_of_dvd (sub_pos.mpr hxy) hdiv
  omega

theorem orbit_impossible (hn : 8 < n) (hne : n ≠ 15) {S : Finset ℤ} (hS : S.card ≤ 4)
    (ha : a ∈ S) (hu : ∀ x ∈ S, IsCoprime x n)
    (h : ∀ x ∈ S, ∃ y ∈ S, y ≡ 2*x [ZMOD n]) : False := by
  obtain ⟨b,hb,he⟩ := h a ha
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp he
  have ht : IsCoprime 2 n := by
    have hh := (hu b hb).add_mul_right_left j
    rw [show b+j*n = 2*a by linear_combination -hj] at hh
    exact hh.of_mul_left_left
  let U := S.image (fun x => x%n)
  have hstep {i : ℤ} (hi : i%n ∈ U) : (2*i)%n ∈ U := by
    obtain ⟨x,hx,hh⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,hy'⟩ := h x hx
    exact Finset.mem_image.mpr ⟨y,hy,hy'.trans ((show x ≡ i [ZMOD n] from hh).mul_left 2)⟩
  have h₁ : a%n ∈ U := Finset.mem_image_of_mem _ ha
  have h₂ := hstep h₁
  have h₄ := hstep h₂
  have h₈ := hstep h₄
  have h₁₆ := hstep h₈
  let T : Finset ℤ := {1,2,4,8,16}
  have hs : T.image (fun i => (i*a)%n) ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    norm_num [← mul_assoc] at h₄ h₈ h₁₆
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · simpa using h₁
    · exact h₂
    · exact h₄
    · exact h₈
    · exact h₁₆
  have hc := (Finset.card_le_card hs).trans (Finset.card_image_le.trans hS)
  rw [Finset.card_image_of_injOn (powers_distinct hn hne ht (hu a ha))] at hc
  exact (by decide : ¬ (5:ℕ) ≤ 4) ((show T.card = 5 by decide) ▸ hc)

end SpectralGeometry.Spin
