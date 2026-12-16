import AstraLive.YoungRuns1a.ModalDecay
import AstraLive.YoungRuns1a.SmoothNear
import AstraLive.YoungRuns1a.BandEntry

namespace YoungRuns1a
open Filter
open scoped Topology ContDiff Classical
noncomputable section

def weightedField (m : ℕ) (f : FieldQ) (p : Cell) :=
  (size p : ℂ)^m * f p.1 p.2

def Lifted (m : ℕ) (f : FieldQ) (u : Lattice) : Prop :=
  u.val = fill (weightedField m f)

namespace Lifted
variable {m : ℕ} {f g : FieldQ} {u v : Lattice}

theorem coord (h : Lifted m f u) (p : Cell) :
    u.val (liftCell p) = (size p : ℂ)^m * f p.1 p.2 := by
  rw [h,fill_lift]
  rfl

theorem off (h : Lifted m f u) {x : Point} (hx : ¬ Quadrant x) :
    u.val x = 0 := by rw [h,fill,ite_eq_right hx]

theorem zero (h : Lifted m f u) (hf : f = 0) : u = 0 := by
  apply lp.ext
  funext x
  rw [h]
  simp [fill,weightedField,hf]

theorem unique (h : Lifted m f u) (h' : Lifted m f v) : u = v :=
  lp.ext (Eq.trans h (Eq.symm h'))

theorem add (h : Lifted m f u) (h' : Lifted m g v) : Lifted m (f+g) (u+v) := by
  unfold Lifted
  funext x
  rw [lp.coeFn_add, Pi.add_apply,h,h']
  simp only [fill,weightedField,Pi.add_apply]
  split <;> simp [mul_add]

theorem scale (h : Lifted m f u) (c : ℂ) : Lifted m (c • f) (c • u) := by
  unfold Lifted
  funext x
  change c * u.val x = _
  rw [h]
  simp only [fill,weightedField,Pi.smul_apply,smul_eq_mul]
  split
  · exact mul_left_comm _ _ _
  · exact mul_zero _

end Lifted

def SmoothQ (F : Local → FieldQ) :=
  ∀ m, ∃ U : Local → Lattice, SmoothNear U ∧ ∀ᶠ q in 𝓝 0, Lifted m (F q) (U q)

namespace SmoothQ

variable {F G : Local → FieldQ}

theorem add (hF : SmoothQ F) (hG : SmoothQ G) :
    SmoothQ (fun q => F q + G q) := by
  intro m
  obtain ⟨U,hu,he⟩ := hF m
  obtain ⟨V,hv,he'⟩ := hG m
  exact ⟨fun q => U q + V q, (hu.and hv).mono (fun _ h => h.1.add h.2),
    (he.and he').mono (fun _ h => h.1.add h.2)⟩

theorem scale {c : Local → ℂ} (hc : SmoothNear c) (hF : SmoothQ F) :
    SmoothQ (fun q => c q • F q) := by
  intro m
  obtain ⟨U,hu,he⟩ := hF m
  exact ⟨fun q => c q • U q,(hc.and hu).mono (fun _ h => h.1.smul h.2),
    he.mono (fun _ h => h.scale _)⟩

end SmoothQ

def depthCoeff (m : ℕ) (d : Cell → ℂ) (p : Cell) : Lattice :=
  ((size p : ℂ)^m * (3/4:ℂ)^(p.1+p.2) * d p) • delta (liftCell p)

theorem geometric_cells (k : ℕ) : Summable (fun p : Cell => size p^k * (3/4)^(p.1+p.2)) := by
  obtain ⟨C,hC⟩ := geometric_moment (4+k)
  have hs : Summable (fun p : Cell => 1/size p^4) := by
    simpa only [Function.comp_def,radius_lift] using summable_radius.comp_injective lift_injective
  apply Summable.of_nonneg_of_le (fun p => by unfold size; positivity) _ (hs.mul_left C)
  intro p
  have hp : 0 < size p := by unfold size; positivity
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm _ (size p^4),
    ← mul_assoc,← pow_add]
  rw [show size p = ((p.1+p.2:ℕ):ℝ)+1 by unfold size; push_cast; ring]
  exact hC _

theorem depth_moments (m : ℕ) {d : Cell → ℂ} (h : ∀ p, ‖d p‖ ≤ 1) :
    AllMoments (depthCoeff m d) := by
  intro k
  refine Summable.of_nonneg_of_le (fun p => by unfold size; positivity) ?_ (geometric_cells (k+m))
  intro p
  have hp : 0 < size p := by unfold size; positivity
  rw [depthCoeff, norm_smul, delta, lp.norm_single (by norm_num), norm_one, mul_one,
    norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp.le, norm_pow,
    show ‖(3/4:ℂ)‖ = 3/4 by norm_num, pow_add (size p), mul_assoc (size p^k) (size p^m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_right (by positivity) (h _)

end
end YoungRuns1a
