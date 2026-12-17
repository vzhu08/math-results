import AstraLive.Defs

noncomputable section
open Finset

namespace BlockWeight

variable {𝕜 V : Type} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

lemma almost (f : V →L[𝕜] 𝕜) (hf : ‖f‖ = 1) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ x : V, ‖x‖ ≤ d ∧ d ≤ ‖f x‖ + ε := by
  let r := max 0 ((d - ε) / d)
  have hr : r < 1 := max_lt zero_lt_one ((div_lt_one hd).mpr (by linarith))
  have hr' : 0 ≤ r := le_max_left _ _
  have hex : ∃ y, r * ‖y‖ < ‖f y‖ := by
    by_contra! h
    exact hr.not_ge (hf ▸ f.opNorm_le_bound hr' h)
  obtain ⟨y, hy⟩ := hex
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr (by intro h; simp [h] at hy)
  let a : 𝕜 := RCLike.ofReal (d / ‖y‖)
  have ha : ‖a‖ = d / ‖y‖ := (RCLike.norm_ofReal _).trans (abs_of_pos (div_pos hd hny))
  have hdy : ‖a‖ * ‖y‖ = d := by rw [ha, div_mul_cancel₀ _ hny.ne']
  have hrd : d - ε ≤ r * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  refine ⟨a • y, by rw [norm_smul, hdy], ?_⟩
  rw [map_smul, norm_smul, ← sub_le_iff_le_add]
  calc
    d - ε ≤ r * d := hrd
    _ = ‖a‖ * (r * ‖y‖) := by rw [mul_left_comm, hdy]
    _ ≤ ‖a‖ * ‖f y‖ := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]

lemma place (ν : ℕ ↪ ℕ) (y : ∀ j, E (ν j)) :
    ∃ z : ∀ i, E i, (∀ j, z (ν j) = y j) ∧ (∀ i, i ∉ Set.range ν → z i = 0) := by
  classical
  let z (i : ℕ) : E i :=
    if h : i ∈ Set.range ν then h.choose_spec ▸ y h.choose else 0
  refine ⟨z, ?_, fun i hi => dite_eq_right hi⟩
  intro j
  have h : ν j ∈ Set.range ν := ⟨j, rfl⟩
  dsimp only [z]
  rw [dite_eq_left h]
  have aux (a b : ℕ) (p : ν a = ν b) : (p ▸ y a : E (ν b)) = y b := by
    have he : a = b := ν.injective p
    subst b
    rfl
  exact aux _ _ h.choose_spec

lemma placed_bound {φ d : ℕ → ℝ} (w : Weight φ) (hd : Saturates φ d)
    (ν : ℕ ↪ ℕ) (z : ∀ i, E i) (hz : ∀ j, ‖z (ν j)‖ ≤ d j)
    (hoff : ∀ i, i ∉ Set.range ν → z i = 0) : Bounds φ z 1 := by
  classical
  intro s
  let t := s.preimage ν ν.injective.injOn
  have hcard : t.card ≤ s.card := by
    rw [← card_image_of_injective t ν.injective]
    exact card_le_card (image_subset_iff.mpr fun _ hi => mem_preimage.mp hi)
  rw [one_mul, ← sum_preimage ν s ν.injective.injOn (fun i => ‖z i‖)
    (fun i _ hi => by rw [hoff i hi, norm_zero])]
  exact (sum_le_sum (fun i _ => hz i)).trans ((hd.2.1 t).trans (w.mono hcard))

variable [∀ i, NormedSpace 𝕜 (E i)]

lemma direction_sum (ν : ℕ ↪ ℕ) (f : ∀ j, E (ν j) →L[𝕜] 𝕜) (hf : ∀ j, ‖f j‖ = 1)
    {φ : ℕ → ℝ} {x : ∀ i, E i} {r : ℝ} (hx : Bounds φ x r) (s : Finset ℕ) :
    ∑ j ∈ s, ‖f j (x (ν j))‖ ≤ r * φ s.card := by
  have h := hx (s.image ν)
  rw [card_image_of_injective _ ν.injective, sum_image ν.injective.injOn] at h
  exact (sum_le_sum fun j _ => by simpa [hf j] using (f j).le_opNorm (x (ν j))).trans h

end BlockWeight
