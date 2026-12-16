import AstraLive.YoungRuns1a.FourierEnergy
import AstraLive.YoungRuns1a.Bilinear

namespace YoungRuns1a
open MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section

abbrev Cell := ℕ × ℕ
def liftCell (p : Cell) : Point := (p.1,p.2)
def lowerPoint (x : Point) : Cell := (x.1.toNat, x.2.toNat)

theorem lower_lift (p : Cell) : lowerPoint (liftCell p) = p := by
  simp [lowerPoint, liftCell]

theorem lift_lower {x : Point} (hx : Quadrant x) : liftCell (lowerPoint x) = x := by
  simp [lowerPoint, liftCell, hx.1, hx.2]

theorem lift_injective : Function.Injective liftCell := Function.LeftInverse.injective lower_lift

theorem projected_val (u : Lattice) (p : Cell) : (projectQ u).val (liftCell p) =
    u.val (liftCell p) := by
  simp [projectQ_apply, Quadrant, liftCell]

variable {u : Lattice} {s : Finset Cell}

def Covers (u : Lattice) (s : Finset Cell) :=
  ∀ x ∉ s.image liftCell, (projectQ u).val x = 0

theorem FiniteInput.covers (hu : FiniteInput u) : ∃ s, Covers u s := by
  obtain ⟨t,ht⟩ := hu
  refine ⟨t.image lowerPoint, fun x hx => ?_⟩
  rw [projectQ_apply]
  split
  · rename_i h
    exact ht _ fun hh => hx (Finset.mem_image.mpr
      ⟨_,Finset.mem_image_of_mem _ hh,lift_lower h⟩)
  · rfl

theorem Covers.finite (h : Covers u s) : FiniteInput (projectQ u) := ⟨_,h⟩

theorem Covers.norm_sq (h : Covers u s) :
    ‖projectQ u‖^2 = ∑ p ∈ s, ‖u.val (liftCell p)‖^2 := by
  rw [← (lattice_norm_sum (projectQ u)).tsum_eq,
    tsum_eq_sum (s := s.image liftCell) (fun x hx => by simp [h x hx]),
    Finset.sum_image lift_injective.injOn]
  simp only [projected_val]

theorem Covers.signed (h : Covers u s) :
    signedTransform (projectQ u) = elementary s (fun p => u.val (liftCell p)) := by
  funext θ
  unfold signedTransform elementary alternant
  simp only [transform_eq h, synth, Finset.sum_image lift_injective.injOn, projected_val,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro r _
  exact mul_left_comm _ _ _

/-- Elementary analysis on a finitely supported input, using conjugate columns. -/
def dual (u : Lattice) (θ : Angle) := conj (signedTransform (projectQ (bar u)) θ)

theorem Covers.barred (h : Covers u s) : Covers (bar u) s := by
  intro x hx
  have he := h x hx
  rw [projectQ_apply] at he ⊢
  rw [bar_apply]
  by_cases hq : Quadrant x <;> simp [hq] at he ⊢
  rw [he]

theorem Covers.dual (h : Covers u s) (θ : Angle) :
    YoungRuns1a.dual u θ = ∑ p ∈ s, u.val (liftCell p) * conj (alternant p θ) := by
  simp only [YoungRuns1a.dual, h.barred.signed, elementary, map_sum, map_mul,
    bar_apply, starRingEnd_self_apply]

theorem signed_parseval (hu : FiniteInput u) :
    (∫ θ, ‖signedTransform (projectQ u) θ‖^2 ∂torus) = 6 * ‖projectQ u‖^2 := by
  obtain ⟨_,h⟩ := hu.covers
  rw [h.signed, h.norm_sq, elementary_parseval]

theorem projectQ_bar (u : Lattice) : projectQ (bar u) = bar (projectQ u) := by
  apply lp.ext
  funext x
  rw [bar_apply, projectQ_apply, projectQ_apply, bar_apply]
  split <;> simp

theorem dual_parseval (hu : FiniteInput u) :
    (∫ θ, ‖dual u θ‖^2 ∂torus) = 6 * ‖projectQ u‖^2 := by
  obtain ⟨_,h⟩ := hu.covers
  simp only [dual, Complex.norm_conj, h.barred.signed, elementary_parseval, bar_apply, h.norm_sq]

theorem dual_energy (hu : FiniteInput u) :
    (∫ θ, spectralWeight θ * ‖dual u θ‖^2 ∂torus) ≤ 36 * energy u := by
  obtain ⟨_,h⟩ := hu.covers
  simp only [dual, Complex.norm_conj]
  refine (weighted_bound h.barred.finite).trans_eq ?_
  rw [projectQ_bar, energy]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : bar (projectQ u) - shift (step i) (bar (projectQ u)) =
      bar (projectQ u - shift (step i) (projectQ u)) := by
    apply lp.ext
    funext x
    simp only [lp.coeFn_sub, Pi.sub_apply, bar_apply, shift_apply, map_sub]
  rw [he, norm_bar]

end
end YoungRuns1a
