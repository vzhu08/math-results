import AstraLive.YoungRuns1a.Commutator
import AstraLive.YoungRuns1a.CoerciveInverse

namespace YoungRuns1a
open scoped InnerProductSpace
noncomputable section

private theorem both_norms (u v : Lattice) (a b : ℝ) (ha : ‖u‖ ≤ a) (hb : ‖u-v‖ ≤ b) :
    ‖v‖ ≤ a+b := by
  rw [← sub_sub_cancel u v]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

theorem Localized.maps_rapid {A : Operator} (hA : Localized A) {u : Lattice} (hu : Rapid u) :
    Rapid (A u) := by
  intro m
  cases m with
  | zero => exact ⟨‖A u‖, by simp⟩
  | succ m =>
    obtain ⟨C,hc,hcomm⟩ := hA.commutator m
    obtain ⟨D,hd⟩ := hu m
    obtain ⟨E,he⟩ := hu (m+1)
    refine ⟨‖A‖*E + C*D, fun R => ?_⟩
    have h := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he R) (norm_nonneg _))
    apply both_norms _ _ _ _ h
    rw [norm_sub_rev]
    exact (hcomm R u).trans (mul_le_mul_of_nonneg_left (hd R) hc)

/-- An inverse estimate on the unweighted space lifts to all polynomial
weights, by induction on the exponent with a uniform cutoff. -/
theorem Localized.rapid_of_image {A : Operator} (hA : Localized A)
    {C : ℝ} (hc : 0 ≤ C) (hinv : ∀ v, ‖v‖ ≤ C * ‖A v‖) {u : Lattice} (hu : Rapid (A u)) :
    Rapid u := by
  intro m
  induction m with
  | zero => exact ⟨‖u‖, by simp⟩
  | succ m ih =>
    obtain ⟨B,hb,hcomm⟩ := hA.commutator m
    obtain ⟨D,hd⟩ := ih
    obtain ⟨E,he⟩ := hu (m+1)
    refine ⟨C * (E + B * D), fun R => (hinv _).trans (mul_le_mul_of_nonneg_left ?_ hc)⟩
    exact both_norms _ _ _ _ (he R)
      ((hcomm R u).trans (mul_le_mul_of_nonneg_left (hd R) hb))

private theorem inverse_bound {A : Operator} {c : ℝ} (hc : 0 < c)
    (ha : ∀ u, c * ‖u‖^2 ≤ (⟪A u,u⟫_ℂ).re) (u : Lattice) : ‖u‖ ≤ c⁻¹ * ‖A u‖ := by
  by_cases h : u = 0
  · simp [h]
  rw [le_inv_mul_iff₀ hc]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
  rw [mul_assoc, ← sq]
  exact (ha u).trans (re_inner_le_norm (𝕜 := ℂ) _ _)

/-- At the constant term it suffices for the perturbation B to map the
whole space to rapid vectors. It need not be small on any weighted space. -/
theorem corrected_rapid_inverse {A B : Operator} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hA : ∀ u, a * ‖u‖^2 ≤ (⟪A u,u⟫_ℂ).re)
    (hT : ∀ u, b * ‖u‖^2 ≤ (⟪(A+B) u,u⟫_ℂ).re)
    (hl : Localized A) (hs : ∀ u, Rapid (B u)) :
    ∃ Q : rapidSpace ≃ₗ[ℂ] rapidSpace, ∀ u : rapidSpace, (Q u).val = (A+B) u.val := by
  let T : rapidSpace →ₗ[ℂ] rapidSpace :=
    (A+B).toLinearMap.restrict fun u hu => rapidSpace.add_mem (hl.maps_rapid hu) (hs u)
  obtain ⟨U,he,_⟩ := coercive_inverse (A+B) hb hT
  have hi : Function.Injective T := by
    intro u v h
    apply Subtype.ext
    apply U.injective
    rw [he, he]
    exact congrArg Subtype.val h
  have ho : Function.Surjective T := by
    intro v
    let u := U.symm v.val
    have hu : (A+B) u = v.val := by rw [← he]; exact U.apply_symm_apply _
    have hv : Rapid (A u) := by
      rw [add_apply] at hu
      rw [eq_sub_of_add_eq hu]
      exact rapidSpace.sub_mem v.property (hs _)
    exact ⟨⟨u, hl.rapid_of_image (inv_nonneg.mpr ha.le) (inverse_bound ha hA) hv⟩,
      Subtype.ext hu⟩
  exact ⟨LinearEquiv.ofBijective T ⟨hi, ho⟩, fun _ => rfl⟩

end
end YoungRuns1a
