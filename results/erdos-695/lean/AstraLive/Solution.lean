import AstraLive.ExitChain

open Erdos695Run

theorem Erdos695Run.exit_after_twos (q m : ℕ → ℕ)
    (hp : ∀ i ≤ 215, Nat.Prime (q i) ∧ 211 < q i)
    (hs : ∀ i < 215, q (i + 1) = m i * q i + 1)
    (ht : ∀ i < 209, m i = 2)
    (hd : m 209 ≠ 2) :
    ∃ i : ℕ, 209 ≤ i ∧ i < 215 ∧ 12 ≤ m i := by
  by_contra hn
  have hm : ∀ i, 209 ≤ i → i < 215 → m i < 12 := by
    intro i hi hi'
    exact Nat.lt_of_not_ge fun h => hn ⟨i, hi, hi', h⟩
  have s0 := initial q m hp hs ht
  obtain ⟨h0, s1⟩ := advance hp hs hm 209 1 (by decide) (by decide) (by decide) s0
  rw [show successors 1 = [2, 8] by decide] at h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
  rw [h0.resolve_left hd] at s1
  obtain ⟨h1, s2⟩ := advance hp hs hm 210 7 (by decide) (by decide) (by decide) s1
  rw [show successors 7 = [6] by decide] at h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
  rw [h1] at s2
  obtain ⟨h2, s3⟩ := advance hp hs hm 211 41 (by decide) (by decide) (by decide) s2
  rw [show successors 41 = [10] by decide] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
  rw [h2] at s3
  obtain ⟨h3, s4⟩ := advance hp hs hm 212 409 (by decide) (by decide) (by decide) s3
  rw [show successors 409 = [8] by decide] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
  rw [h3] at s4
  obtain ⟨h4, s5⟩ := advance hp hs hm 213 3271 (by decide) (by decide) (by decide) s4
  rw [show successors 3271 = [8] by decide] at h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  rw [h4] at s5
  obtain ⟨h5, _⟩ := advance hp hs hm 214 26167 (by decide) (by decide) (by decide) s5
  rw [show successors 26167 = [] by decide] at h5
  exact List.not_mem_nil h5
