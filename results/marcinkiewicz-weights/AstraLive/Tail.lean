import AstraLive.Rates

open Finset

namespace BlockWeight
variable {φ : ℕ → ℝ}

lemma tail_test (w : Weight φ) {d : ℕ → ℝ} (hd : Saturates φ d)
    {e : ℕ → ℝ} (he : Summable e) {r : ℝ}
    (h : ∀ s : Finset ℕ, ∑ i ∈ s, d i ≤ r * φ s.card + ∑ i ∈ s, e i) :
    1 ≤ r := by
  by_contra! hr
  obtain ⟨t, hrt, ht⟩ := exists_between hr
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp he (t - r) (sub_pos.mpr hrt)
  obtain ⟨m, hm⟩ := s.exists_nat_subset_range
  obtain ⟨u, hu, hne, hlt⟩ := hd.2.2 m t ht
  have hdj : Disjoint u s := disjoint_left.mpr fun i hi hi' =>
    (Nat.not_lt_of_le (hu i hi)) (mem_range.mp (hm hi'))
  have he' := (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hs u hdj :
    |∑ i ∈ u, e i| < t - r)
  have hh := mul_le_mul_of_nonneg_left (w.ge_one (card_pos.mpr hne)) (sub_nonneg.mpr hrt.le)
  linarith [h u]

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]

lemma bound_nonneg (w : Weight φ) {x : ∀ i, E i} {r : ℝ} (h : Bounds φ x r) :
    0 ≤ r := by
  have h' := h {0}
  simp [w.one] at h'
  exact (norm_nonneg _).trans h'

lemma norm_le_bound (w : Weight φ) {x : ∀ i, E i} {r : ℝ} (h : Bounds φ x r) :
    blockNorm φ x ≤ r :=
  csInf_le ⟨0, fun _ ha => bound_nonneg w ha⟩ h

lemma sub_bounds {x y : ∀ i, E i} {a b : ℝ} (hx : Bounds φ x a) (hy : Bounds φ y b) :
    Bounds φ (x - y) (a + b) := by
  intro s
  rw [add_mul]
  apply le_trans _ (add_le_add (hx s) (hy s))
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_sub_le (x i) (y i)

lemma zero_bounds (φ : ℕ → ℝ) : Bounds (E := E) φ 0 0 := by
  intro s
  simp

end BlockWeight
