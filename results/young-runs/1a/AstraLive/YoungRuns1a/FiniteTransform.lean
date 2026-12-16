import AstraLive.YoungRuns1a.Parseval

namespace YoungRuns1a
open MeasureTheory
open scoped Classical
noncomputable section

def FiniteInput (u : Lattice) := ∃ s : Finset Point, ∀ x ∉ s, u.val x = 0

variable {u v : Lattice}

theorem FiniteInput.shifted (hu : FiniteInput u) (d : Point) : FiniteInput (shift d u) := by
  obtain ⟨s,hs⟩ := hu
  refine ⟨s.image (fun x => x-d), fun x hx => hs (x+d) ?_⟩
  exact fun h => hx (Finset.mem_image.mpr ⟨x+d,h,add_sub_cancel_right _ _⟩)

theorem FiniteInput.sub (hu : FiniteInput u) (hv : FiniteInput v) : FiniteInput (u-v) := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  refine ⟨s ∪ t, fun x hx => ?_⟩
  simp only [Finset.mem_union, not_or] at hx
  rw [lp.coeFn_sub, Pi.sub_apply, hs x hx.1, ht x hx.2, sub_zero]

theorem lattice_norm_sum (u : Lattice) : HasSum (fun x => ‖u.val x‖^2) (‖u‖^2) := by
  simpa using lp.hasSum_norm lattice_two_pos u

def transform (k : Point → Point) (u : Lattice) (θ : Angle) :=
  ∑' x : Point, u.val x * mode (k x) θ

theorem transform_eq {s : Finset Point} (h : ∀ x ∉ s, u.val x = 0) (k : Point → Point) :
    transform k u = synth s k u.val := by
  funext θ
  exact tsum_eq_sum fun x hx => by rw [h x hx, zero_mul]

theorem transform_parseval (hu : FiniteInput u) (k : Point → Point) (hk : Function.Injective k) :
    (∫ θ, ‖transform k u θ‖^2 ∂torus) = ‖u‖^2 := by
  obtain ⟨s,hs⟩ := hu
  rw [transform_eq hs]
  refine (parseval s k hk u.val).trans ?_
  rw [← (lattice_norm_sum u).tsum_eq]
  symm
  exact tsum_eq_sum (s := s) fun x hx => by simp [hs x hx]

theorem transform_integrable (hu : FiniteInput u) (k : Point → Point) :
    Integrable (fun θ => ‖transform k u θ‖^2) torus := by
  obtain ⟨s,hs⟩ := hu
  rw [transform_eq hs]
  exact synth_integrable _ _ _

theorem transform_sub (hu : FiniteInput u) (hv : FiniteInput v) (k : Point → Point)
    (θ : Angle) : transform k (u-v) θ = transform k u θ - transform k v θ := by
  obtain ⟨s,hs⟩ := hu
  obtain ⟨t,ht⟩ := hv
  have hx (x : Point) (h : x ∉ s ∪ t) : u.val x = 0 := hs _ (fun a => h (Finset.mem_union_left _ a))
  have hy (x : Point) (h : x ∉ s ∪ t) : v.val x = 0 := ht _ (fun a => h (Finset.mem_union_right _ a))
  have hz (x : Point) (h : x ∉ s ∪ t) : (u-v).val x = 0 := by
    rw [lp.coeFn_sub, Pi.sub_apply, hx _ h, hy _ h, sub_zero]
  rw [transform_eq hx, transform_eq hy, transform_eq hz]
  simp only [synth, lp.coeFn_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

def direction (r : Order3) (x : Point) := freq x.1 x.2 r
def shiftedFreq (r : Order3) (x : Point) := freq (x.1+1) (x.2+1) r

theorem shifted_injective (r : Order3) : Function.Injective (shiftedFreq r) := by
  intro x y h
  have he : x + (1,1) = y + (1,1) := fixed_order_injective r h
  exact add_right_cancel he

theorem transform_shift (u : Lattice) (r : Order3) (d : Point) (θ : Angle) :
    transform (shiftedFreq r) (shift d u) θ =
      transform (shiftedFreq r) u θ * star (mode (direction r d) θ) := by
  unfold transform
  rw [← tsum_mul_right, ← (Equiv.addRight d).tsum_eq
    (fun x => u.val x * mode (shiftedFreq r x) θ * star (mode (direction r d) θ))]
  apply tsum_congr
  intro x
  have he : shiftedFreq r x = shiftedFreq r (x+d) - direction r d := by
    cases r <;> ext <;> simp [shiftedFreq, direction, freq] <;> ring
  change (shift d u).val x * mode (shiftedFreq r x) θ =
    u.val (x+d) * mode (shiftedFreq r (x+d)) θ * _
  rw [shift_apply, he, mode_sub, mul_assoc]
  rfl

end
end YoungRuns1a
