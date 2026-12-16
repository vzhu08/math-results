import AstraLive.YoungRuns1a.Columns

namespace YoungRuns1a
open MeasureTheory
open scoped Classical
noncomputable section

/-- Zero extension from nonnegative coordinates. -/
def fill (g : Cell → ℂ) (x : Point) : ℂ :=
  if Quadrant x then g (lowerPoint x) else 0

theorem fill_lift (g : Cell → ℂ) (p : Cell) : fill g (liftCell p) = g p := by
  rw [fill, lower_lift, ite_eq_left (by simp [Quadrant,liftCell])]

theorem fill_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (φ : Point → ℂ → E) (hz : ∀ x, φ x 0 = 0) (g : Cell → ℂ) (a : E) :
    HasSum (fun p => φ (liftCell p) (g p)) a ↔ HasSum (fun x => φ x (fill g x)) a := by
  have he (x : Point) (hx : x ∉ Set.range liftCell) : φ x (fill g x) = 0 := by
    rw [fill, ite_eq_right (fun h => hx ⟨_, lift_lower h⟩), hz]
  simpa only [Function.comp_def, fill_lift] using lift_injective.hasSum_iff
    (f := fun x => φ x (fill g x)) (a := a) he

theorem fill_mem {g : Cell → ℂ} (h : Summable (fun p => ‖g p‖^2)) :
    Memℓp (fill g) 2 := by
  apply (memℓp_gen_iff lattice_two_pos).mpr
  have hs := (fill_hasSum (fun _ z => ‖z‖^2) (by simp) g _).mp h.hasSum
  simpa using hs.summable

def filled {g : Cell → ℂ} (h : Summable (fun p => ‖g p‖^2)) : Lattice :=
  ⟨fill g, fill_mem h⟩

theorem norm_filled {g : Cell → ℂ} (h : Summable (fun p => ‖g p‖^2)) :
    ‖filled h‖^2 = ∑' p, ‖g p‖^2 :=
  (lattice_norm_sum (filled h)).unique
    ((fill_hasSum (fun _ z => ‖z‖^2) (by simp) g _).mp h.hasSum)

theorem filled_lift {g : Cell → ℂ} (h : Summable (fun p => ‖g p‖^2)) (p : Cell) :
    (filled h).val (liftCell p) = g p := fill_lift g p

variable {φ : Columns} {C : ℝ} {f : Angle → ℂ}

def ColumnBound.output (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) : Lattice :=
  filled (h.summable hc hp hf)

theorem ColumnBound.output_lift (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) (p : Cell) :
    (h.output hc hp hf).val (liftCell p) = ∫ θ, φ p θ * f θ ∂torus :=
  filled_lift _ _

theorem ColumnBound.output_norm (h : ColumnBound φ C) (hc : 0 < C)
    (hp : ∀ p, Continuous (φ p)) (hf : Continuous f) :
    ‖h.output hc hp hf‖^2 ≤ C * powerIntegral f := by
  rw [output, norm_filled]
  exact h.bessel hc hp hf

end
end YoungRuns1a
