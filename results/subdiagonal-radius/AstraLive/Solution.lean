import AstraLive.Shift

noncomputable section
namespace Subdiag

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A common power bound below one in the rescaled metrics forces nilpotence. -/
theorem power_vanishes (X : H → H) (m : ℕ) (c : ℝ) (hc : c < 1)
    (models : ∀ r : ℝ, 1 ≤ r → ∃ (B : H → H) (Y : H →ₗ[ℝ] H),
      (∀ x : H, Y (B x) = r • B (X x)) ∧
      (∀ x : H, ‖B x‖ ^ 2 = ‖x‖ ^ 2 + ‖Y (B x)‖ ^ 2) ∧
      (∀ z : H, ‖(⇑Y)^[m] z‖ ^ 2 ≤ c * ‖z‖ ^ 2)) :
    ∀ x : H, X^[m] x = 0 := by
  have iter_smul (Y : H →ₗ[ℝ] H) (r : ℝ) (n : ℕ) (z : H) :
      (⇑Y)^[n] (r • z) = r • (⇑Y)^[n] z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply, map_smul, ih]
  have le_sq (r : ℝ) (hr : 1 ≤ r) : r ≤ r ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (zero_le_one.trans hr) hr
  -- Allow an error bound K independent of the scale r.
  have aux : ∀ (n : ℕ) (u : H) (K : ℝ), 0 ≤ K →
      (∀ r : ℝ, 1 ≤ r → ∃ (B : H → H) (Y : H →ₗ[ℝ] H),
        (∀ x : H, Y (B x) = r • B (X x)) ∧
        (∀ x : H, ‖B x‖ ^ 2 = ‖x‖ ^ 2 + ‖Y (B x)‖ ^ 2) ∧
        r ^ 2 * (‖(⇑Y)^[n] (B u)‖ ^ 2 - c * ‖B u‖ ^ 2) ≤ K) →
      X^[n] u = 0 := by
    intro n
    induction n with
    | zero =>
      intro u K hK hm
      change u = 0
      by_contra hu
      let d := (1 - c) * ‖u‖ ^ 2
      have hd : 0 < d :=
        mul_pos (sub_pos.mpr hc) (pow_pos (norm_pos_iff.mpr hu) 2)
      let r := K / d + 1
      have hr : 1 ≤ r := le_add_of_nonneg_left (div_nonneg hK hd.le)
      have hlarge : K < r ^ 2 * d := by
        apply (div_lt_iff₀ hd).mp
        have hlt : K / d < r := lt_add_of_pos_right _ zero_lt_one
        exact hlt.trans_le (le_sq r hr)
      obtain ⟨B, Y, _, hB, hbound⟩ := hm r hr
      change r ^ 2 * (‖B u‖ ^ 2 - c * ‖B u‖ ^ 2) ≤ K at hbound
      have huB : ‖u‖ ^ 2 ≤ ‖B u‖ ^ 2 := by
        rw [hB u]
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hdB : d ≤ ‖B u‖ ^ 2 - c * ‖B u‖ ^ 2 := by
        calc
          d ≤ (1 - c) * ‖B u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left huB (sub_nonneg.mpr hc.le)
          _ = ‖B u‖ ^ 2 - c * ‖B u‖ ^ 2 := by ring
      exact (not_le_of_gt hlarge)
        ((mul_le_mul_of_nonneg_left hdB (sq_nonneg r)).trans hbound)
    | succ n ih =>
      intro u K hK hm
      rw [Function.iterate_succ_apply]
      -- Passing to X u increases the error bound by at most ‖u‖².
      refine ih (X u) (K + ‖u‖ ^ 2) (add_nonneg hK (sq_nonneg _)) ?_
      intro r hr
      obtain ⟨B, Y, hY, hB, hbound⟩ := hm r hr
      refine ⟨B, Y, hY, hB, ?_⟩
      have hr2 : 1 ≤ r ^ 2 := hr.trans (le_sq r hr)
      have hstep := le_of_mul_le_mul_left
        (hbound.trans (le_mul_of_one_le_left hK hr2))
        (lt_of_lt_of_le zero_lt_one hr2)
      have hscale (z : H) : ‖r • z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [Function.iterate_succ_apply, hY u, iter_smul, hscale,
        hB u, hY u, hscale] at hstep
      have hc' : c * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hc.le
      refine le_trans ?_ (add_le_add hstep hc')
      exact le_of_eq (by ring)
  intro x
  refine aux m x 0 le_rfl ?_
  intro r hr
  obtain ⟨B, Y, hY, hB, hp⟩ := models r hr
  exact ⟨B, Y, hY, hB, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r)
    (sub_nonpos.mpr (hp (B x)))⟩

end Subdiag
